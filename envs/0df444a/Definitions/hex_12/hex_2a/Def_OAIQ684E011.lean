-- Prove2me | Definitions.hex_12.hex_2a.Def_OAIQ684E011
-- name    : OAIQ684E011
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:23:59.05034+00:00
-- url     : https://prove2.me/theorems/122af93b-cd40-5af1-9aea-638e075c0497
-- title:
--   Definitions bundle OAIQ684E011 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 394 declarations of OpenAI's Lean: 220 definitions, 64 inductive types or structures, 1 instance and 109 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.NativeGrid.earlier`, `OAI.Computability.MultitapeWeakETH.NativeGrid.headerInput`, `OAI.Computability.MultitapeWeakETH.NativeGrid.leaf`, `OAI.Computability.MultitapeWeakETH.NativeGrid.readKernel`, `OAI.Computability.MultitapeWeakETH.NativeGrid.refreshKernel`, `OAI.Computability.MultitapeWeakETH.NativeGrid.withBanks`, `OAI.Computability.MultitapeWeakETH.OperandSpan.span`, `OAI.Computability.MultitapeWeakETH.PackedSwitches.Legal`, `OAI.Computability.MultitapeWeakETH.PackedSwitches.control`, `OAI.Computability.MultitapeWeakETH.PackedSwitches.legalEquiv`, `OAI.Computability.MultitapeWeakETH.PackedSwitches.read`, `OAI.Computability.MultitapeWeakETH.PackedSwitches.write`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.compareSpan`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.input`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.atSite`, `OAI.Computability.MultitapeWeakETH.SparseIteration.Branches`, `OAI.Computability.MultitapeWeakETH.SparseIteration.Input`, `OAI.Computability.MultitapeWeakETH.SparseIteration.Leaves`, `OAI.Computability.MultitapeWeakETH.SparseIteration.Param`, `OAI.Computability.MultitapeWeakETH.SparseIteration.Work`, `OAI.Computability.MultitapeWeakETH.SparseIteration.answer`, `OAI.Computability.MultitapeWeakETH.SparseIteration.clipped`, `OAI.Computability.MultitapeWeakETH.SparseIteration.execute`, `OAI.Computability.MultitapeWeakETH.SparseIteration.front`, `OAI.Computability.MultitapeWeakETH.SparseIteration.parameters`, `OAI.Computability.MultitapeWeakETH.SparseIteration.positive`, `OAI.Computability.MultitapeWeakETH.SparseIteration.prepend`, `OAI.Computability.MultitapeWeakETH.SparseIteration.test`, `OAI.Computability.MultitapeWeakETH.SparseIteration.visit`, `OAI.Computability.MultitapeWeakETH.SparseIteration.work`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.branchFuelAt`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.MonomialQuery`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.coeff`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.monomial`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.sumLocal`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.valueAt`, `OAI.Computability.MultitapeWeakETH.TerminalWords.edges`, `OAI.Computability.MultitapeWeakETH.TerminalWords.firstSlot`, `OAI.Computability.MultitapeWeakETH.TerminalWords.inverse`, `OAI.Computability.MultitapeWeakETH.TerminalWords.widths` and 244 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_HistoryRefreshQuery`, `MultitapeWeakETH_HistoryVisit`, `MultitapeWeakETH_LocalResidue`, `MultitapeWeakETH_OperandSpan`, `MultitapeWeakETH_RefreshDiagonal`, `MultitapeWeakETH_RefreshOperands`, `MultitapeWeakETH_ResidueMonomial`, `MultitapeWeakETH_ShrinkKernelReader`, `MultitapeWeakETH_ShrinkMapEntry`, `MultitapeWeakETH_SparseIteration`, `MultitapeWeakETH_SparseNode`, `MultitapeWeakETH_SparseRun`, `MultitapeWeakETH_SupplyCoordinates`, `MultitapeWeakETH_SwitchBankReads`, `MultitapeWeakETH_SwitchChecks`, `MultitapeWeakETH_SwitchPayloads`, `MultitapeWeakETH_TerminalFields`, `MultitapeWeakETH_TerminalProgram`, `MultitapeWeakETH_TerminalSlots`, `MultitapeWeakETH_VariableSetup`, `MultitapeWeakETH_WitnessForestCodes`, `MultitapeWeakETH_WitnessPushNames`, `MultitapeWeakETH_WitnessReplyBound`, `MultitapeWeakETH_WitnessWalk`, `MultitapeWeakETH_WitnessWalkRank`, `MultitapeWeakETH_WitnessWalkSpace`, `VPVNP_CompressionDegreeCoverage`, `VPVNP_CompressorBlockGroups`, `VPVNP_CompressorBlockHeadSequence`, `VPVNP_CompressorBlockHeadStability`, `VPVNP_CompressorBlockHeadWindows`, `VPVNP_CompressorBlockHeaderPacket`, `VPVNP_CompressorBlockHeaderPlan`, `VPVNP_CompressorBlockHeaderRun`, `VPVNP_CompressorBlockIndex`, `VPVNP_CompressorBlockMetadataWindows`, `VPVNP_CompressorBlockProgram`, `VPVNP_CompressorBundleFixedGatherScan`, `VPVNP_CompressorBundleKeyTable`, `VPVNP_CompressorBundleRankedTable`, `VPVNP_CompressorCanonicalNativeTapes`, `VPVNP_CompressorChoiceRAM`, `VPVNP_CompressorDescriptorScalars`, `VPVNP_CompressorDescriptorSpace`, `VPVNP_CompressorFlatRowOperands`, `VPVNP_CompressorFlatRowWorker`, `VPVNP_CompressorGreedyLevelPlan`, `VPVNP_CompressorGreedyPlannerFootprint`, `VPVNP_CompressorGreedyVisitWalk`, `VPVNP_CompressorHeaderOperands`, `VPVNP_CompressorLogAccess`, `VPVNP_CompressorOnlineBranchCut`, `VPVNP_CompressorPassTimeline`, `VPVNP_CompressorPayloadCall`, `VPVNP_CompressorPrefixWorkerFit`, `VPVNP_CompressorPublishedHeadWindows`, `VPVNP_CompressorPublishedHeadsRun`, `VPVNP_CompressorRecordGreedy`, `VPVNP_CompressorRecordGreedyWalk`, `VPVNP_CompressorRecordIncidenceLayout`, `VPVNP_CompressorRecordRefresh`, `VPVNP_CompressorRecordRefreshAdmitted`, `VPVNP_CompressorRecordRefreshAllSlots`, `VPVNP_CompressorRecordRefreshAllocation`, `VPVNP_CompressorRecordRefreshBaseOutput`, `VPVNP_CompressorRecordRefreshBuild`, `VPVNP_CompressorRecordRefreshDemandScan`, `VPVNP_CompressorRecordRefreshExpanderROM`, `VPVNP_CompressorRecordRefreshExternal`, `VPVNP_CompressorRecordRefreshFinish`, `VPVNP_CompressorRecordRefreshNewSlots`, `VPVNP_CompressorRecordRefreshPhases`, `VPVNP_CompressorRecordRefreshPrepare`, `VPVNP_CompressorRecordRefreshPrepareAllocation`, `VPVNP_CompressorRecordRefreshReadback`, `VPVNP_CompressorRecordRefreshSupplyScan`, `VPVNP_CompressorRecordSlots`, `VPVNP_CompressorRecordTermScores`, `VPVNP_CompressorRecordsBlockPlanner`, `VPVNP_CompressorRecordsBundleGraph`, `VPVNP_CompressorRecordsBundleKeys`, `VPVNP_CompressorRecordsBundlePrefixGraph`, `VPVNP_CompressorRecordsBundlePrefixRAM`, `VPVNP_CompressorRecordsBundleRank`, `VPVNP_CompressorRecordsBundleScan`, `VPVNP_CompressorRecordsBundleWidthScatter`, `VPVNP_CompressorRecordsCopyIncidence`, `VPVNP_CompressorRecordsDemandOutput`, `VPVNP_CompressorRecordsDemandRoles`, `VPVNP_CompressorRecordsDemandWidths`, `VPVNP_CompressorRecordsDirectory`, `VPVNP_CompressorRecordsLevelCalendar`, `VPVNP_CompressorRecordsOnline`, `VPVNP_CompressorRecordsOrdinalRun`, `VPVNP_CompressorRecordsPortRankRAM`, `VPVNP_CompressorRecordsRankedDirectory`, `VPVNP_CompressorRecordsSelectedScoreRun`, `VPVNP_CompressorRecordsShrink`, `VPVNP_CompressorRecordsShrinkGreedy`, `VPVNP_CompressorRecordsShrinkGreedyLayout`, `VPVNP_CompressorRecordsShrinkGreedyPhases`, `VPVNP_CompressorRecordsShrinkPreimages`, `VPVNP_CompressorRecordsShrinkTagColumn`, `VPVNP_CompressorRefreshArgumentPlan`, `VPVNP_CompressorRefreshBeforeSelector`, `VPVNP_CompressorRefreshCopyPackets`, `VPVNP_CompressorRefreshCoreHeader`, `VPVNP_CompressorRefreshCorePackets`, `VPVNP_CompressorRefreshFrontFrame`, `VPVNP_CompressorRefreshHeaderGroup`, `VPVNP_CompressorRefreshLevelDirectory`, `VPVNP_CompressorRefreshLevelRecipe`, `VPVNP_CompressorRefreshMapOperands`, `VPVNP_CompressorRefreshPayloadSpace`, `VPVNP_CompressorRefreshPlacementPacket`, `VPVNP_CompressorRefreshPlacementRows`, `VPVNP_CompressorRefreshScheduledRuns`, `VPVNP_CompressorRefreshStageFrame`, `VPVNP_CompressorRefreshStageSupport`, `VPVNP_CompressorRefreshStageVisits`, `VPVNP_CompressorRefreshTermDataFrame`, `VPVNP_CompressorRefreshTraversalHeaders`, `VPVNP_CompressorRefreshVerifiedStages`, `VPVNP_CompressorScheduledGreedyRates`, `VPVNP_CompressorScriptSnapshot`, `VPVNP_CompressorScriptWindow`, `VPVNP_CompressorSelectedTerms`, `VPVNP_CompressorShrinkABSliceOperands`, `VPVNP_CompressorShrinkABSliceProgress`, `VPVNP_CompressorShrinkABSliceWindow`, `VPVNP_CompressorShrinkBundlePlan`, `VPVNP_CompressorShrinkHeaderReads`, `VPVNP_CompressorShrinkKernelSlices`, `VPVNP_CompressorShrinkLevelSpace`, `VPVNP_CompressorShrinkMotifAbsolute`, `VPVNP_CompressorShrinkScoreOperands`, `VPVNP_CompressorShrinkSelectedTailPackets`, `VPVNP_CompressorShrinkSlotFootprint`, `VPVNP_CompressorShrinkTermRecipe`, `VPVNP_CompressorSlotCopyLayout`, `VPVNP_CompressorSlotOrder`, `VPVNP_CompressorSlotOutputLayout`, `VPVNP_CompressorSlotOwnerAgreement`, `VPVNP_CompressorSlotOwnerDecode`, `VPVNP_CompressorSourceGroups`, `VPVNP_CompressorSourceOnline`, `VPVNP_CompressorSourceSequence`, `VPVNP_CompressorTermRecordScan`, `VPVNP_CompressorTermWorkerScan`, `VPVNP_CompressorWindowPackets`, `VPVNP_CompressorWindowPrepared`, `VPVNP_CompressorWorkspaceIntervals`, `VPVNP_LiveAuxiliaryHeaders`, `VPVNP_PairShrinkABFrameAddress`, `VPVNP_PairShrinkCDFieldAddress`, `VPVNP_PairShrinkHiddenSlots`, `VPVNP_PairShrinkRoleMapLabels`, `VPVNP_PairShrinkSurvivingOperands`, `VPVNP_PairShrinkSurvivingPointers`, `VPVNP_PairShrinkSurvivingRect`, `VPVNP_PairShrinkSurvivingSelected`, `VPVNP_PairSimulationMapResidentRows`, `VPVNP_PairTraversalNativeRows`, `VPVNP_PairTraversalScanDirectory`, `VPVNP_PrimedStackRAMCode`.
--
--   **Imports.** It imports the published bundle `Def_SubexponentialSAT`; the bundles `OAIQ684E005`, `OAIQ684E006`, `OAIQ684E007` and `OAIQ684E008` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E016`, `OAIQ684E017`, `OAIQ684E034` and `OAIQ684E035`; the statements `OAI.Computability.MultitapeWeakETH.NativeGrid.guarded_visitor`, `OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration`, `OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_branches`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.sumLocal_eq`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.sumLocal_poly`, `OAI.Computability.MultitapeWeakETH.variable_count_decision`, `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.ab_run`, `OAI.Computability.VPVNP.CompressorRecords.CurrentGraph.Current.publish`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.offset_hidden`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.offset_party`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.group`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.header_walk`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.absolute_input`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.role_address`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.Build.core_access` and `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.Group.append`; the proofs of `OAI.Computability.MultitapeWeakETH.FactorizedCompression.selected_degree`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.sumLocal_eq`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.sumLocal_poly`, `OAI.Computability.MultitapeWeakETH.variable_count_decision`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.offset_hidden`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.offset_party`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.header_walk`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.visit_native`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.absolute_input`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.role_address`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.mate_footprint` and `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.Group.append`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_ec.hex_0f.Def_OAIQ684E005
import Definitions.hex_4d.hex_a3.Def_OAIQ684E006
import Definitions.hex_67.hex_ad.Def_OAIQ684E007
import Definitions.hex_78.hex_47.Def_OAIQ684E008

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchPayloads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.NetworkKernel.History.branchChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.NetworkKernel.Term.pushChoice_exponents _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Encoding independent stage registers in the actual lifted wire payloads -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open NearSquareRoot.Benes VPVNP VPVNP.Compression VPVNP.NetworkKernel
open scoped Classical
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)

def read (z : Payloads stages a g l) : Registers m g l :=
  fun i x => z (edgeAt stages t ha i x) (offsetAt stages t ha i x)

/-- Fill the selected slot at each address. Bits on the unused slot are zero,
and padding slots have no bit indices at all. -/
def write (r : Registers m g l) : Payloads stages a g l :=
  fun e k =>
    let i := e.1.1
    let slot := e.2
    if h : slot.val < 2 then
      let off : Fin (2^l) := ⟨k.val,by
        have hk := k.isLt
        change _ < (if slot.val < 2 then 2^l else 0) at hk
        simpa [h] using hk⟩
      let x := (packed g l).symm (e.1.2,off)
      if portAt stages t ha i x = slot then r i x else false
    else false

theorem read_write (r : Registers m g l) : read stages t ha (write stages t ha r) = r := by
  funext i x
  simp only [read,write,edgeAt,portAt_lt,dite_true,offsetAt,lane,Fin.eta,Prod.mk.eta,
    Equiv.symm_apply_apply,ite_true, if_true]

theorem write_clamped (r : Registers m g l) (v : (state stages a g l).network.Site) :
    Clamped stages t ha v (WireTensor.edgeAssignment _ _ (write stages t ha r) v) := by
  intro x hx s hs ne
  have eq : (packed g l).symm (v.2,(packed g l x).2) = x := by
    rw [← hx]; exact (packed g l).symm_apply_apply x
  change write stages t ha r (v,s) _ = false
  simp only [write,hs,dite_true,Fin.eta,eq,ite_eq_right (Ne.symm ne)]

theorem write_read (z : Payloads stages a g l)
    (clamp : ∀ v, Clamped stages t ha v (WireTensor.edgeAssignment _ _ z v)) :
    write stages t ha (read stages t ha z) = z := by
  funext e k
  obtain ⟨⟨i,v⟩,s⟩ := e
  by_cases hs : s.val < 2
  · let off : Fin (2^l) := ⟨k.val,by
      have hk := k.isLt
      change _ < (if s.val < 2 then 2^l else 0) at hk
      simpa [hs] using hk⟩
    let x := (packed g l).symm (v,off)
    have eq : packed g l x = (v,off) := (packed g l).apply_symm_apply _
    have hv : lane x = v := congrArg Prod.fst eq
    have ho : (packed g l x).2 = off := congrArg Prod.snd eq
    by_cases matchPort : portAt stages t ha i x = s
    · simp only [write,hs,dite_true]
      change (if portAt stages t ha i x = s then read stages t ha z i x else false) = _
      rw [ite_eq_left matchPort]
      unfold read edgeAt
      congr 1
      · exact Prod.ext (Prod.ext rfl hv) matchPort
      · apply (Fin.heq_ext_iff (by change (if (portAt stages t ha i x).val < 2 then 2^l else 0) =
            (if s.val < 2 then 2^l else 0); rw [matchPort])).mpr
        exact congrArg Fin.val ho
    · have hc := clamp (i,v) x hv s hs (Ne.symm matchPort)
      simp only [write,hs,dite_true]
      change (if portAt stages t ha i x = s then read stages t ha z i x else false) = _
      rw [ite_eq_right matchPort]
      exact (by simpa [WireTensor.edgeAssignment,ho,off] using hc.symm)
  · have hk := k.isLt
    change _ < (if s.val < 2 then 2^l else 0) at hk
    simp [hs] at hk

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchChecks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.NetworkKernel.History.branchChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.NetworkKernel.Term.pushChoice_exponents _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local checks on the packed lifted graph and their unique extensions -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open NearSquareRoot.Benes VPVNP VPVNP.Compression VPVNP.NetworkKernel
open scoped Classical
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)

theorem emit_shared (z : Payloads stages a g l) (v : site m g) (s : Fin (2^l)) :
    emit stages t ha v (shared stages z v) s = read stages t ha z v.1 (addressAt v.2 s) := rfl

theorem receive_shared (z : Payloads stages a g l) (v : site m g) (s : Fin (2^l)) :
    let i := (finRotate _).symm v.1
    receive stages t ha v (shared stages z v) s =
      read stages t ha z i ((switchAt stages t i).symm (addressAt v.2 s)) := rfl

abbrev Legal (z : Payloads stages a g l) :=
  ∀ v, Checks stages t ha v (shared stages z v)

theorem legal_iff (z : Payloads stages a g l) :
    Legal stages t ha z ↔
    (∀ v, Clamped stages t ha v (shared stages z v)) ∧
      SwitchFlow.Continuous (switchAt stages t) (read stages t ha z) := by
  constructor
  · intro ok
    refine ⟨fun v => (ok v).1,?_⟩
    intro i x
    let y := switchAt stages t i.castSucc x
    let v : site m g := (i.succ,lane y)
    have eq := congrFun ((ok v).2 (Fin.succ_ne_zero _)) (packed g l y).2
    rw [emit_shared,receive_shared] at eq
    have key : addressAt (lane y) (packed g l y).2 = y := (packed g l).symm_apply_apply _
    simpa only [v,prev_succ,key,y,Equiv.symm_apply_apply] using eq
  · rintro ⟨clamp,flow⟩ ⟨j,v⟩
    refine ⟨clamp _,?_⟩
    intro hj
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    funext s
    rw [emit_shared,receive_shared]
    simp only [prev_succ]
    have eq := flow i ((switchAt stages t i.castSucc).symm (addressAt v s))
    simpa only [Equiv.apply_symm_apply] using eq

/-- Exactly one legal assignment of all shared bits for each input word bank. -/
def legalEquiv : (_root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l) → Bool) ≃ {z : Payloads stages a g l // Legal stages t ha z} where
  toFun x :=
    let r := SwitchFlow.lift (switchAt stages t) x
    ⟨write stages t ha r, (legal_iff stages t ha _).mpr
      ⟨write_clamped stages t ha r,by rw [read_write]; exact SwitchFlow.lift_continuous _ _⟩⟩
  invFun z := read stages t ha z.val 0
  left_inv x := by simp [read_write,SwitchFlow.lift,SwitchFlow.partialPerm]
  right_inv z := by
    apply Subtype.ext
    obtain ⟨clamp,flow⟩ := (legal_iff stages t ha _).mp z.property
    change write stages t ha (SwitchFlow.lift _ (read stages t ha z.val 0)) = _
    rw [← SwitchFlow.continuous_eq _ flow, write_read stages t ha z.val clamp]

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedStackRAMCode
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straight-line word code for the preorder counter

Each operation emits one instruction of the finite burst machine. Guards jump to
the program's reject instruction. The same block may occupy any prescribed
sequence of program counters, so stack and counter operations can be inserted
between the loops which read nondeterministic grammar choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedStackRAM

open BurstRAM BurstRAM.PrivateRAM

variable {p r k w : ℕ}

/-- Start at the entry of the actual opcode table. Registers may be supplied
by a preceding part of the same call. A standalone call supplies all zeros. -/
theorem execute_template (ops : List (Op r k)) (result : Fin r) (pub : Fin k → Word w)
    (state : Word w) (regs : Regs w r) (priv : Word w → Word w) (mem : Memory w) :
    let M := (template ops result).instantiate w pub
    BurstRAM.execute M.program (1 + ops.length) ⟨M.entry, state, regs, priv⟩ mem [] =
      run ops pub state (fun rs _ => some ⟨[], some (rs result)⟩) regs mem := by
  let M := (template ops result).instantiate w pub
  have hb : M.code ⟨ops.length + 1, by omega⟩ = .reject := by
    simp [M, template, Template.instantiate, Instr.resize, show ¬ops.length+1 < ops.length by omega]
  have he := (template_contains ops result pub).execute hb state regs priv mem [] 1
  have hret : M.code ⟨ops.length, by omega⟩ = .returnState result := by
    simp [M, template, Template.instantiate, Instr.resize]
  change _ = run ops M.publicData state _ regs mem
  apply he.trans
  congr 1
  funext rs m
  change BurstRAM.execute M.program 1 ⟨_, state, rs, priv⟩ m [] = _
  simp [BurstRAM.execute, program_step, hret, Instr.run]

end PrimedStackRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word code for the greedy descriptor choices

A vertex's record contains a fixed number of forbidden expressions. Each
expression is the xor of the words named by its row of pointers. A color
test uses one pointer to the neighbor's current assignment. The tag tests
in Appendix C use the arc displacement, up to two increments, and the
neighbor's current offset. Zero terms can be supplied by a shared zero cell.
The instruction table is fixed once the degree and row arity are fixed.

Starting from candidate zero, each pass increments the candidate exactly
when it occurs among the forbidden expressions. The length of that list
bounds the number of passes needed, including when entries are repeated.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Observable execution of one complete vertex visit. The output label is
stored externally and the persistent return word is the next record address. -/
def Visit (m : Memory w) (base : Word w) (arity n : ℕ) (v : Word w) : Prop :=
  let P := (visitMachine w arity n).program
  ∃ es, execute P (1 + (visitCode arity n).length) (P.start base) m [] =
      some ⟨es, some (m (base + 1).val)⟩ ∧
    after m es = writeMemory m (m base.val) v ∧
    es.length = 12 + ((4 * arity + 4) * n + 4) * n ∧
    countProbes es = 3 + 2 * arity * n * n

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordIncidenceLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared incidence columns between compressor levels

The same slot numbering serves cursor, shrink and refresh states. This module records the
three actual columns independently of the three base columns. A packed six-column layout
assigns each cell a distinct address for the entire state, including at every parallel slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IncidenceDirectory

open BurstRAM Compression CursorRAM

variable {w a l : ℕ}

/-- Column addresses are disjoint through the last actual slot, and all slot IDs fit. -/
structure Layout (T : IncidenceDirectory w) (X : State a l) : Prop where
  fit : Fintype.card X.Base * 2^l * 2^a ≤ 2^w
  apart : ∀ (c d : Fin 6) (i j : Word w), i.val < Fintype.card X.Base * 2^l * 2^a →
    j.val < Fintype.card X.Base * 2^l * 2^a → ((T.column c + i).val = (T.column d + j).val ↔ c = d ∧ i = j)

end CompressorRecords.IncidenceDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native execution of a level-major descriptor directory

Every row supplies a worker tag, a starting cursor, an exclusive stop, and
a fixed-pitch parameter bank. The dispatcher executes the controller, then
the chosen worker for all its data calls, and then returns to the controller.
The row theorem composes an actual verified source run with any remaining
directory. Its cost is linear in the source calls plus probes and the row
count, with constants fixed by the catalog.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Directory

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {d w : ℕ} (C : Catalog d) (ports : Ports w)

/-- Separation of the active parameter bank from the two mutable control
cells. The controller snapshots the full source row before writing the bank. -/
def FrameFits : Prop :=
  arity C+1 ≤ 2^w ∧ ∀ j : Fin (arity C+1),
    ports.activeFrame + (j.val : Word w) ≠ ports.ordinal ∧ ports.activeFrame + (j.val : Word w)
      ≠ ports.tag

end CompressorRecords.Schedule.Directory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor addresses across compressor levels

Appendix E uses a fixed number of words per slot and position. We allocate
the controller header, its active frame and its directory first. Each level
then has a persistent header, six packed incidence columns, and rectangular
tables of fixed-width slot records. The old levels remain addressable
after the next level has been written. The initial column addresses agree
with the native cursor scan. Both exclusive cursors and addresses fit a
machine word throughout the logarithmic block schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorSpace

open BurstRAM CursorBounds Filter
open scoped Fin.CommRing

variable (L : Layout)

/-- Consecutive table IDs give nonoverlapping physical intervals. -/
theorem tableEnd_le_tableBase (level : ℕ) {a b : Fin L.shape.tables} (h : a < b) :
    tableBase L level a + tableWords L ≤ tableBase L level b := by
  have hmul := Nat.mul_le_mul_right (tableWords L) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hmul
  simp only [tableBase]
  omega

end CompressorRecords.DescriptorSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefresh
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directly indexed records of the degree-restoring step

A source bundle specifies the old base arc and the remaining lane. Its numbered segments
are in source-port order. At the destination the incoming slot and translated port index
the same segment. We relate the emitted offset and width records to the bit indices of the
actual refresh kernel, including local diagonal checks and the two copies of the off-diagonal
demand. We also give the endpoint and width tables for the external, expander and dummy slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh

variable {V H L : Type} {D dH d₀ : ℕ} [AddCommGroup H] [AddCommGroup L]
variable (G : LiftedSlots V D (H × L)) (port : H ≃ Fin D) (w : (V × Fin D) × (H × L) → ℕ)

/-- Destination slot lookup inverts the remaining-lane translation and then the port
translation. In particular, it retains the prefix total of the *source* ordering. -/
def incomingRecord (q : Arc (V × L) D) : SegmentRecord (V × L) D :=
  let b := (bundleTarget G).symm q.1
  outgoingRecord G port w (b, (bundlePort G port b).symm q.2)

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshExternal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External segment arrays on the actual dyadic refresh graph

Starting with the old widths and the translated bundle directory in memory, the native
pass constructs both ends of every external segment. Its row count is the old degree times
the position count. Its offsets agree with the concatenation used by the kernel even when
widths vary arbitrarily between lanes of the same bundle.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh RefreshRAM
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {V L : Type} [AddCommGroup L] {a n bits : ℕ}
variable (X : LiftedSlots V (2 ^ a) (BitWord a × L))
  (ord : (V × L) × Fin (2 ^ a) ≃ Fin n)
  (w : (V × Fin (2 ^ a)) × (BitWord a × L) → ℕ)
  (p : Fin 8 → BurstRAM.Word bits) (A : Input bits)

/-- Contents required in the old width table and in the two fixed-width columns of the
directory. The initial values at unused addresses are immaterial. -/
structure Directory (fit : n * 2 ^ a ≤ 2 ^ bits) : Prop where
  degree : (p 0).val = 2 ^ a
  old : ∀ e, (A.width (idWord ord fit e)).val = groupedWidths (bitWordFinEquiv a) w e
  target : ∀ b, (A.target (bundleWord ord fit b)).val = (ord (bundleTarget X b)).val
  shift : ∀ b, (A.shift (bundleWord ord fit b)).val = (bitWordFinEquiv a (X.displacement (b.1.1,b.2)).1).val

variable {fit : n * 2 ^ a ≤ 2 ^ bits}

/-- Decode each numbered row directly to the old width, destination bundle or port shift.
Blank padding past the three table extents is assigned zero. -/
def graphInput : Input bits where
  width i := if h : i.val < n * 2 ^ a then Fin.ofNat _
    (groupedWidths (bitWordFinEquiv a) w ((numbered ord).symm ⟨i.val,h⟩)) else 0
  target b := if h : b.val < n then Fin.ofNat _ (ord (bundleTarget X (ord.symm ⟨b.val,h⟩))).val else 0
  shift b := if h : b.val < n then
    let old := ord.symm ⟨b.val,h⟩
    Fin.ofNat _ (bitWordFinEquiv a (X.displacement (old.1.1,old.2)).1).val else 0

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numeric addresses in the shrinking placement pass

An old position is scanned in base, color-mask, slot-label, tag, residual-lane order.
The four directory reads are the base color, base offset, base slot mate, and its
displacement. The low tag and lane fields are kept together when the offset and the
base displacement are applied. This computes both possible layout owners even when
the two endpoints are thin.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Shrink

open Compression

variable {V : Type} {n a g : ℕ}

theorem packedIndex_val (order : V ≃ Fin n) (x : Packed V a g) :
    (packedIndex order x).val = packedNumber order x := by
  change (bitWordFinEquiv g x.2.2).val + 2^g * (bitWordFinEquiv (J a) x.2.1).val +
    (2^(J a)*2^g) * (order x.1).val = _ * 2^(J a+g) + (_ * _ + _)
  rw [pow_add]
  ring

end CompressorRecords.Shrink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleKeys
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bundle addresses and relative sorting keys from physical source ports

The classifying scan reads both thickness flags and the bundle assignment at each
endpoint. Its table separates thick wires from CD wires while retaining every
old port as its absolute identifier. Sorting keys remove the residual lane and
retain the original port, mask, and slot-label fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleKeys

open Compression VPVNP.CompressorRecords.Shrink

variable {V : Type} {n a g : ℕ}
variable (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin n)
local notation "P" => orderedDyadicPacking G order

/-- Numeric owner of either kind of bundle in the combined count and row arrays. -/
def bundleAddress (b : Packed V a g × Fin (2^a)) : ℕ := packedNumber order b.1 * 2^a+b.2.val

/-- Compute an old arc's within-bundle sort key from the decoded source number and outgoing
slot, using the thick-wire or CD ordering as selected. -/
def keyAt (both : Bool) (e : OldArc V a g) : ℕ :=
  let f := Shrink.decode a (colors a) (J a+g) (oldNumber order (sourcePosition e))
  numericKey (2^a) (2^(J a)) (2^(colors a)) f.base (f.low/2^g) e.1.2.val f.mask f.slot both

/-- Four stored placement columns and the source and target vertices of the assigned
bundle, expressed solely in terms of the constructed packing. -/
def siteRow (layout : Bool) (x : Old V a g) : Shrink.Row ℕ :=
  let e := (P).assignedBundle x
  ⟨packedNumber order x.1, packedNumber order e.1, packedNumber order ((P).siteGraph.target e).1,
   join a (packedNumber order e.1) e.2.val, decide ((P).thick x),
   packedNumber order ((P).placement layout x)⟩

end CompressorRecords.BundleKeys

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorScalars
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the six level scalars for the online compressor

A header describes the current graph and the fixed pass that will consume it.
The initial burst reads the generated cursor parameter frame. Each subsequent
burst reads the preceding level header. Its vertex count grows by the tag radix
for a shrink and by the old degree for a refresh. Its lane count is the preceding
residual radix. The destination address is the worker's first public operand.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorSpace.Scalars

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe Compression
open scoped Fin.CommRing

variable {a b c w : ℕ}

/-- Complete normal-entry specification, including the six natural values,
the frame for the next pass, and preservation of all other addresses. -/
def Publishes (L : Layout) (i : Fin L.levels) (six : 6 ≤ L.shape.scalarFields)
    (row : FormulaRow 3) (p : Pass a b) (V l : ℕ) (pub : Fin 5 → Word w)
    (src : Word w) (m : Memory w) : Prop :=
  let M := row.recipe.table.instantiate w pub
  let rep := row.recipe.report pub src m
  let out := after m rep.events
  BurstRAM.execute M.program (row.recipe.code.length+1) (M.program.start src) m [] = some rep ∧
    rep.result = some (src+1) ∧
    (∀ j : Fin 6, (out (scalarHead L i (fieldIndex L six j))).val = values p V l j) ∧
    Present p V l (pub 0) out ∧
    (∀ address, address < levelStart L i ∨ levelStart L i + 6 ≤ address → out address = m address) ∧
    rep.events.length = row.recipe.code.length ∧ rep.probes = row.recipe.reads+6 ∧ choiceBits rep.events = []

end CompressorRecords.DescriptorSpace.Scalars

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online controller for repeated descriptor phases

The finite controller contains the planner tags for an initial sequence and
for one compression block. On each entry it reads the current ordinal and
the total number of phases. A quotient and remainder recover the current
block and its phase. The controller writes the planner tag and returns the address of the
current block header. The subsequent row launch increments the ordinal.
At the total it accepts. The same finite instruction table serves every block count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.LevelCalendar

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w d : ℕ}

/-- The accepting calendar report after reading the ordinal and total phase count, with no
continuation state. -/
def closedReport (pub : Fin 5 → Word w) (m : Memory w) : Report w := ⟨boot pub m,none⟩

/-- The capacity test consumes two reads and accepts at or beyond the
exclusive bound. Nonempty branch strings are rejected. -/
theorem execute_closed (A : Calendar d) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (bs : List Bool) (closed : m (pub 3).val ≤ m (pub 2).val) {cap : ℕ} (hc : 6 ≤ cap) :
    execute (machine A pub).program cap ((machine A pub).program.start s) m bs =
      if bs = [] then some (closedReport pub m) else none := by
  obtain ⟨f,rfl⟩ : ∃ f, cap = f+6 := ⟨cap-6,by omega⟩
  rw [atStart]
  by_cases hb : bs = [] <;>
    simp (config := {decide := true}) [execute, step, code_head, headCode, Instr.resize, Instr.run,
      Config.put, not_lt_of_ge closed, hb, closedReport, boot, Report.prepend]

end CompressorRecords.Schedule.LevelCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native online descriptor program

Stage zero launches the freshly constructed row. The data workers come
next, followed by the calendar and the row recipes. A data worker's
closing call returns to the calendar. A recipe's accepting call returns
to stage zero, which snapshots its actual output row. The calendar is the
only accepting terminal stage of the scheduled path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {d initial phases w : ℕ} {C : Catalog d}

variable (plan : Config C initial phases)

local notation "q₀" => initial+phases
local notation "D₀" => N d q₀

theorem calendar_stop (ports : Ports w) (state : Word w) (m : Memory w)
    (htag : m ports.tag.val = LiveStageLink.tagWord w (calendarIndex d q₀)) (fits : D₀ ≤ 2^w)
    (stop : m ports.rows.val ≤ m ports.ordinal.val) {cap : ℕ} (hcap : 6+2*D₀+5 ≤ cap) :
    execute (program plan ports) cap ((program plan ports).start state) m [] =
      some (linked ports (calendarIndex d q₀) (LevelCalendar.closedReport ports.data m)) := by
  apply call plan ports _ state m [] htag fits hcap
  simp only [slots, calendarIndex, Fin.addCases_right, Fin.cons_zero]
  exact LevelCalendar.execute_closed (calendar plan) ports.data state m [] stop le_rfl

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveAuxiliaryHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sparse initialization of the auxiliary pair counter

The live group stores the prescribed §11 header in a separate area of its
external memory. Only the cut lengths, index bits, advice bits, actual exterior
bits and nominated histogram words are written. The two exterior fields use
fixed capacities for addressing even when an endpoint has an empty cut.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveAuxiliaryHeaders

open BurstRAM PrimedInputRAM

variable {w : ℕ}

open BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

/-- Each native word-copy call performs one read and one write and advances the
persistent cursor without branching. -/
theorem copyWord_native (pub : Fin 3 → Word w) (state : Word w) (m : Memory w) :
    let offset := state - pub 0
    let src := pub 1 + offset
    let dst := pub 2 + offset
    let machine := (template copyWord 7).instantiate w pub
    ∃ es, execute machine.program 12 (machine.program.start state) m [] =
        some ⟨es, some (state + 1)⟩ ∧
      after m es = writeMemory m dst (m src.val) ∧ es.length = 11 ∧
      countProbes es = 2 ∧ choiceBits es = [] := by
  dsimp only
  let src := pub 1 + (state - pub 0)
  let dst := pub 2 + (state - pub 0)
  let es : List (Event w) := [.tick, .tick, .tick, .tick, .tick, .read src (m src.val),
    .tick, .tick, .write dst (m src.val), .tick, .tick]
  refine ⟨es, ?_, rfl, rfl, rfl, rfl⟩
  change execute ((template copyWord 7).instantiate w pub).program (1 + copyWord.length)
    ⟨_, state, fun _ ↦ 0, fun _ ↦ 0⟩ m [] = _
  rw [execute_template, run_eq_trace]
  simp (config := { decide := true }) [copyWord, trace, Op.effect, Function.update, es, src, dst,
    show BinaryOp.add.eval = (· + · : Word w → Word w → Word w) from rfl,
    show BinaryOp.sub.eval = (· - · : Word w → Word w → Word w) from rfl]

end LiveAuxiliaryHeaders

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling a finite block of native scans

Each phase contains its worker and exactly the expressions for that worker's
public bank. The phase's position in the program determines the tag written
by its planner. The initial sequence and one complete block determine the
instruction table. The number of repeated blocks enters through the runtime
row count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe PrimedStackRAM Schedule
open scoped Fin.CommRing

namespace Script

variable (A : Script)

theorem phase_param (j : Fin A.size) (i : Fin (A.visit j).worker.params) :
    (A.phase j).params (i.castLE (params_le_arity A.catalog j)) = (A.visit j).params i := by
  simp only [phase,Phase.ofParams]
  split_ifs with h
  · rfl
  · exact False.elim (h i.isLt)

end Script

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initial and per-substep header visits

The initial cursor frame occupies scalar offsets six through thirteen.
Every level starts with a scalar visit and an array-head visit. At block
boundaries the next level is published with terminal metadata. Starting
another block relabels the same header in place, so a last block can end
with no residual lanes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockHeaderPlan

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe BlockPlanner LevelFields DescriptorSpace
open scoped Fin.CommRing

theorem firstHeader_eval {w : ℕ} (L : Layout) (base : Word w) (m : Memory w) (s : Word w)
    (hb : base = (L.base : Word w))
    (hr : m (base + 8).val = (directoryRows L : Word w)) :
    firstHeader.eval (Workspace.ports L.shape.arity base).data s m = (levelStart L 0 : Word w) := by
  change (base+((11+L.shape.arity : ℕ) : Word w)) +
    ((base+((11+L.shape.arity : ℕ) : Word w)-(base+9))+1) * m (base+8).val = _
  rw [hr,hb]
  simp only [levelStart, levelsBase, directoryBase, plannerTag, frameBase, Nat.zero_mul,
    Nat.add_zero, Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

end CompressorRecords.BlockHeaderPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological publication of selected compressor level headers

The input header of each substep begins in terminal format. The first visit
relabels it in place using the selected pass. The second visit computes the
output state's terminal scalars. The third visits the new header and writes
its incidence and table pointers using the initial level's capacities.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockHeaderRun

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe DescriptorSpace LevelFields
open scoped Fin.CommRing

variable {w a b : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

/-- Physical effects of the incidence/table pointer visit. -/
structure HeadsRun (L : Layout) (i : Fin L.levels) (rows : ℕ) (m : Memory w) : Prop where
  execute : let row := DescriptorHeads.publisher L.shape
    let M := (row.recipe.table.instantiate w (headPorts (header w L i) (header w L 0))).program
    BurstRAM.execute M (row.recipe.code.length+1) (M.start 0) m [] = some (headReport L i m)
  result : (headReport L i m).result = some 1
  incidence : ∀ j : Fin 6, after m (headReport L i m).events (incidenceHead L i j) =
    (incidenceBase L i rows j : Word w)
  tables : ∀ j : Fin L.shape.tables, after m (headReport L i m).events (tableHead L i j) =
    (tableBase L i j : Word w)
  outside : ∀ x, x < levelStart L i + L.shape.scalarFields ∨ incidenceStart L i ≤ x →
    after m (headReport L i m).events x = m x
  cost : let row := DescriptorHeads.publisher L.shape
    (headReport L i m).events.length = row.recipe.code.length ∧
      (headReport L i m).probes = row.recipe.reads+(L.shape.tables+3+3) ∧ choiceBits (headReport L i m).events = []

variable (v : SelectedLevel B f hf)

/-- All three reports execute with the actual post-memory of their predecessor.
The published input fields express the selected pass, and the output's terminal
fields can serve as the input of the next substep. -/
structure Substep (L : Layout) (i j : Fin L.levels) (six : 6 ≤ L.shape.scalarFields)
    (m : Memory w) : Prop where
  relabel : Scalars.Publishes L i six (inputRow v) (Scalars.ofOrigin v.origin)
    (Fintype.card v.input.Base) v.inputLanes (scalarPorts (header w L i)) (header w L i) m
  advance : Scalars.Publishes L j six (outputRow v) (.terminal v.outputExponent)
    (Fintype.card (v.pass.next v.term).Base) v.outputLanes
    (scalarPorts (header w L j)) (header w L i) (inputMemory v L i m)
  heads : HeadsRun L j v.outputSlots (outputMemory v L i j m)
  input : Published L i v (Scalars.ofOrigin v.origin).expanderDegree (finalMemory v L i j m)
  output : Scalars.Present (.terminal v.outputExponent) (Fintype.card (v.pass.next v.term).Base) v.outputLanes
    (header w L j) (finalMemory v L i j m)
  firstCounts : ∀ t : Fin 3, finalMemory v L i j m (header w L 0+(t.val : Word w)).val =
    m (header w L 0+(t.val : Word w)).val
  outside : ∀ x, (x < levelStart L i ∨ levelStart L i+6 ≤ x) →
    (x < levelStart L j ∨ levelStart L j+6 ≤ x) →
    (x < levelStart L j+L.shape.scalarFields ∨ incidenceStart L j ≤ x) →
    finalMemory v L i j m x = m x

end CompressorRecords.BlockHeaderRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOrdinalRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordinal worker scans inside the guarded compressor dispatcher

A worker may return a dense ordinal, a strided address, or another
computed cursor. At each genuine source call its result advances to the
next cursor and its writes preserve the active frame and control cells.
These properties turn the raw segment into the guarded trace used by
the online launcher, while retaining the worker's own graph invariant.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OrdinalRun

open BurstRAM Schedule
open scoped Fin.CommRing

variable {d w : ℕ} (C : Catalog d) (worker : Fin d) (ports : Ports w)

/-- Mutable control cells and every word read from the active worker frame. -/
def ControlCell (params : ℕ) (ports : Ports w) (x : ℕ) : Prop :=
  x = ports.tag.val ∨ x = ports.ordinal.val ∨ x = ports.rows.val ∨
    ∃ j : Fin (params+1), x = (ports.activeFrame+(j.val : Word w)).val

/-- The two memories agree on the stage tag, ordinal, row count, and the active frame's
stopping cursor and parameter words. -/
def Preserved (params : ℕ) (ports : Ports w) (before after : Memory w) : Prop :=
  ∀ x, ControlCell params ports x → after x = before x

theorem ready_of_preserved {pub : Fin (C worker).params → Word w} {stop : Word w} {mem next : Memory w}
    (ready : Ready C worker ports pub stop mem) (stable : Preserved (C worker).params ports mem next) :
    Ready C worker ports pub stop next := by
  refine ⟨(stable _ (.inl rfl)).trans ready.1,?_,?_⟩
  · have h := stable _ (.inr (.inr (.inr ⟨0, rfl⟩)))
    change next (ports.activeFrame+(0 : Word w)).val = mem (ports.activeFrame+(0 : Word w)).val at h
    simpa only [add_zero,stopWord] using h.trans (by simpa only [add_zero,stopWord] using ready.2.1)
  · funext j
    exact (stable _ (.inr (.inr (.inr ⟨j.succ,rfl⟩)))).trans (congrFun ready.2.2 j)

end CompressorRecords.OrdinalRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshStageFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guarded deterministic compressor scans

The source call at ordinal `j` emits a concrete list of events and returns
`j+1`. Bounds on the read and write addresses of those events preserve the
scheduler's frame and control words throughout the scan. The resulting
trace can be replayed after the scheduler changes its own cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.StageFrame

open BurstRAM Schedule OrdinalRun SourceTransport
open scoped Fin.CommRing

variable {w d : ℕ} {Q : Type*}

/-- Establish ordinal order, terminal invariant and all accessed addresses before the
scheduler installs any worker frame. -/
theorem scan (P : BurstRAM.Program w Q) (fuel : ℕ) (first N : ℕ)
    (I : ℕ → Memory w → Prop) (events : Memory w → Word w → List (Event w))
    (readable writable : ℕ → Prop)
    (native : ∀ j, first ≤ j → j < N → ∀ m, execute P fuel (P.start (j : Word w)) m [] =
      some ⟨events m (j : Word w), some ((j : Word w)+1)⟩)
    (step : ∀ j, first ≤ j → j < N → ∀ m, I j m →
      I (j+1) (after m (events m (j : Word w))) ∧ Reads readable (events m (j : Word w)) ∧
        Writes writable (events m (j : Word w)))
    (first_le : first ≤ N) (m : Memory w) (rs : List (Report w)) (inv : I first m)
    (run : runSegment P fuel (some (first : Word w)) m (List.replicate (N-first) []) = some rs) :
    Scanned first N rs ∧ I N (after m (eventLog rs)) ∧
      Reads readable (eventLog rs) ∧ Writes writable (eventLog rs) := by
  have visit (count j : ℕ) (hj : first ≤ j) (size : j + count = N) (m : Memory w)
      (inv : I j m) (rs : List (Report w))
      (run : runSegment P fuel (some (j : Word w)) m (List.replicate count []) = some rs) :
      Scanned j N rs ∧ I N (after m (eventLog rs)) ∧
        Reads readable (eventLog rs) ∧ Writes writable (eventLog rs) := by
    induction count generalizing j m rs with
    | zero =>
      change some [] = some rs at run
      cases Option.some.inj run
      have h : j = N := by omega
      subst j
      exact ⟨.done _,inv,fun _ _ h ↦ (List.not_mem_nil h).elim,fun _ _ h ↦ (List.not_mem_nil h).elim⟩
    | succ count ih =>
      have hlt : j < N := by omega
      obtain ⟨next,rd,wr⟩ := step j hj hlt m inv
      rw [List.replicate_succ, runSegment, native j hj hlt m] at run
      simp only [← Nat.cast_add_one, Option.map_eq_some_iff] at run
      obtain ⟨tail, ht, rfl⟩ := run
      let rep : Report w := ⟨events m (j : Word w), some ((j+1 : ℕ) : Word w)⟩
      obtain ⟨vt,vi,vr,vw⟩ := ih (j+1) (by omega) (by omega) (after m rep.events) next tail ht
      refine ⟨.next hlt rfl vt, ?_, ?_, ?_⟩
      · change I N ((rep.events ++ eventLog tail).foldl update m)
        rwa [List.foldl_append]
      · intro a v ha
        exact (List.mem_append.mp ha).elim (rd a v) (vr a v)
      · intro a v ha
        exact (List.mem_append.mp ha).elim (wr a v) (vw a v)
  exact visit (N-first) first le_rfl (by omega) m inv rs run

end CompressorRecords.StageFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recording the two slot numbers of each surviving arc

In the third scan of Appendix E, each new position receives two lists of
actual arc identifiers, one for each orientation. Translating the original
CD source to lane zero gives the integer key used by the packed graph.
Each key occurs once per incidence list. Counting smaller keys in that list
therefore computes the same slot number as sorting. The two ranks occupy
separate fields at a common absolute arc address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Slots

open Compression Compression.SurvivingSlots Compression.PackingData BurstRAM

variable {V H Tag L : Type*} {d c N J nL : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable (subdiv : Fin 4 → ℕ)

theorem baseRow_nodup (layout : Bool) (pick : Fin 4 → PackedRole) (s : Site V Tag L)
    (r : IncidentRow (endpoint (P.survivingRole layout) pick (subdiv := subdiv)) s) :
    (r.ids.map (baseId P subdiv)).Nodup := by
  apply r.nodup.map_on
  intro x hx y hy h
  let f := incidentBaseEquiv P subdiv layout pick s
  let x' := (⟨x, (r.complete _).mp hx⟩ : {a // endpoint (P.survivingRole layout) pick a = s})
  let y' := (⟨y, (r.complete _).mp hy⟩ : {a // endpoint (P.survivingRole layout) pick a = s})
  exact congrArg Subtype.val (f.injective (Subtype.ext (show (f x').val = (f y').val from h)))

theorem baseRow_complete (layout : Bool) (pick : Fin 4 → PackedRole) (s : Site V Tag L)
    (r : IncidentRow (endpoint (P.survivingRole layout) pick (subdiv := subdiv)) s)
    (z : Id P.BaseMotif subdiv) :
    z ∈ r.ids.map (baseId P subdiv) ↔ endpoint (P.roleBase layout) pick z = packedBase s := by
  let f := incidentBaseEquiv P subdiv layout pick s
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact (f ⟨a, (r.complete _).mp ha⟩).property
  · intro h
    let z' := (⟨z, h⟩ : {z // endpoint (P.roleBase layout) pick z = packedBase s})
    exact List.mem_map.mpr ⟨(f.symm z').val, (r.complete _).mpr (f.symm z').property,
      congrArg Subtype.val (f.apply_symm_apply z')⟩

variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J)

/-- Counting smaller keys computes the zero-based position in the sorted row. -/
def rowRank (i : Id P.Motif subdiv) (ids : List (Id P.Motif subdiv)) : ℕ :=
  ids.countP fun j ↦ decide (relativeKey P subdiv vertices tags j < relativeKey P subdiv vertices tags i)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

variable [Module (ZMod 2) Tag]

/-- Both word-sort ranks agree with the regularized graph, for every absolute
arc and arbitrary input visitation order in the two local lists. -/
theorem actualSlot_numbers (hc : 2 ≤ c) (hφ : P.slots.ValidTagOffsets P.tagShift P.offset)
    (layout : Bool) {d' : ℕ} (hd : survivingDegree d c subdiv ≤ d') (hJ : 1 < J)
    (i : Id P.Motif subdiv)
    (outRow : IncidentRow (endpoint (P.survivingRole layout) (sourceRole layout))
      (endpoint (P.survivingRole layout) (sourceRole layout) i))
    (inRow : IncidentRow (endpoint (P.survivingRole layout) (targetRole layout))
      (endpoint (P.survivingRole layout) (targetRole layout) i)) :
    let := P.slotIdentifierOrder vertices tags subdiv
    let I := P.regularizedSlotIndexing hc hφ layout subdiv hd tags hJ
    let z := baseId P subdiv i
    rowRank P subdiv vertices tags i outRow.ids = (I.outgoing (.inl z)).2.val ∧
      rowRank P subdiv vertices tags i inRow.ids = (I.incoming (.inl z)).2.val := by
  let := P.slotIdentifierOrder vertices tags subdiv
  let z := baseId P subdiv i
  let O := outRow.ids.map (baseId P subdiv)
  let D := inRow.ids.map (baseId P subdiv)
  have atBase (pick : Fin 4 → PackedRole) : endpoint (P.roleBase layout) pick z =
      packedBase (endpoint (P.survivingRole layout) pick i) :=
    (incidentBaseEquiv P subdiv layout pick _ ⟨i, rfl⟩).property
  have hO a : a ∈ O.toFinset ↔ endpoint (P.roleBase layout) (sourceRole layout) a =
      endpoint (P.roleBase layout) (sourceRole layout) z := by
    rw [List.mem_toFinset, atBase]; exact baseRow_complete _ _ _ _ _ outRow a
  have hD a : a ∈ D.toFinset ↔ endpoint (P.roleBase layout) (targetRole layout) a =
      endpoint (P.roleBase layout) (targetRole layout) z := by
    rw [List.mem_toFinset, atBase]; exact baseRow_complete _ _ _ _ _ inRow a
  have hn := paddedSlot_numbers (endpoint (P.roleBase layout) (sourceRole layout))
    (endpoint (P.roleBase layout) (targetRole layout))
    (P.roleDisplacement layout (sourceRole layout) (targetRole layout))
    (fun a ↦ (P.survivingSlot_bases_ne hφ layout (subdiv := subdiv) ⟨a.1, a.2.1.1, a.2.2⟩).symm)
    (card_endpoint _ _ subdiv (P.card_roleBase hc layout)) (card_endpoint _ _ subdiv (P.card_roleBase hc layout))
    hd (cycleTags tags) (cycleTags_ne tags hJ) z O.toFinset D.toFinset hO hD
  have rout := (baseRow_nodup P subdiv layout (sourceRole layout) _ outRow).card_eq_countP
    (P := (· < z))
  have rin := (baseRow_nodup P subdiv layout (targetRole layout) _ inRow).card_eq_countP
    (P := (· < z))
  rw [List.countP_map] at rout rin
  exact ⟨rout.symm.trans hn.1.symm, rin.symm.trans hn.2.symm⟩

open BurstRAM.PrivateRAM PrimedStackRAM

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordering actual compressor arc records at each endpoint

In a single endpoint fiber the high-order relative key already distinguishes
all genuine arcs. Hence adding the absolute lane as a low-order address digit
preserves their order. The padding records come afterwards, in dummy-number
order at the unique dummy source for this fiber.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Slots

open Compression Compression.PackingData Compression.SurvivingSlots

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- Base identifier used by the regularized slot permutation. -/
def paddedBaseId : ActualId P subdiv pad → PaddedId (V × Tag) (Id P.BaseMotif subdiv) pad :=
  Sum.map (baseId P subdiv) (fun x ↦ (packedBase x.1, x.2))

theorem genuine_lt_dummy (i : Id P.Motif subdiv) (x : Site V Tag L × Fin pad) :
    arcAddress P subdiv vertices tags lanes pad (.inl i) < arcAddress P subdiv vertices tags lanes pad (.inr x) := by
  let a := finProdFinEquiv (relativeKey P subdiv vertices tags i, lanes (P.sourceLane i.2.1))
  let s := finProdFinEquiv (vertices x.1.1, finProdFinEquiv (tags x.1.2.1, lanes x.1.2.2))
  change a.val < keyCount N J d c subdiv * nL + (finProdFinEquiv (s, x.2)).val
  exact a.isLt.trans_le (Nat.le_add_right _ _)

theorem dummy_lt_dummy (s : Site V Tag L) (a b : Fin pad) :
    arcAddress P subdiv vertices tags lanes pad (.inr (s,a)) <
      arcAddress P subdiv vertices tags lanes pad (.inr (s,b)) ↔ a < b := by
  let site := finProdFinEquiv (vertices s.1, finProdFinEquiv (tags s.2.1, lanes s.2.2))
  change keyCount N J d c subdiv * nL + (a.val + pad * site.val) <
    keyCount N J d c subdiv * nL + (b.val + pad * site.val) ↔ a.val < b.val
  omega

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- A zero-based position within the endpoint row obtained by scanning the
entire numeric address space. -/
abbrev addressRank (layout side : Bool) (i : ActualId P subdiv pad) :=
  Fintype.card {j : ActualId P subdiv pad //
    actualEnd P subdiv tags layout side j = actualEnd P subdiv tags layout side i ∧
    arcAddress P subdiv vertices tags lanes pad j < arcAddress P subdiv vertices tags lanes pad i}

theorem addressRank_dummy (hc : 2 ≤ c) (layout side : Bool) (s : Site V Tag L) (a : Fin pad) :
    addressRank P subdiv vertices tags lanes layout side (.inr (s,a)) = survivingDegree d c subdiv + a.val := by
  classical
  let A := arcAddress P subdiv vertices tags lanes pad
  let ep := actualEnd P subdiv tags layout side (pad := pad)
  let real := Equiv.subtypeEquivRight (fun j : Id P.Motif subdiv ↦
    show ep (.inl j) = ep (.inr (s,a)) ∧ A (.inl j) < A (.inr (s,a)) ↔ ep (.inl j) = ep (.inr (s,a)) from
      and_iff_left (genuine_lt_dummy P subdiv vertices tags lanes j (s,a)))
  let dummy : {x : Site V Tag L × Fin pad //
      ep (.inr x) = ep (.inr (s,a)) ∧ A (.inr x) < A (.inr (s,a))} ≃ {b : Fin pad // b.val < a.val} := {
    toFun x := ⟨x.1.2, by
      have hs := (dummyEnd tags side).injective x.2.1
      have h := x.2.2
      rcases x with ⟨⟨s', b⟩, _⟩
      change s' = s at hs
      subst s'
      exact (dummy_lt_dummy P subdiv vertices tags lanes s b a).mp h⟩
    invFun b := ⟨(s,b), rfl, (dummy_lt_dummy P subdiv vertices tags lanes s b a).mpr b.2⟩
    left_inv x := Subtype.ext (Prod.ext ((dummyEnd tags side).injective x.2.1).symm rfl)
    right_inv _ := rfl }
  change Fintype.card {j // ep j = ep (.inr (s,a)) ∧ A j < A (.inr (s,a))} = _
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum, Fintype.card_congr real, Fintype.card_congr dummy,
    Fintype.card_fin_lt_of_le a.isLt.le]
  exact congrArg (· + a.val) (genuineEnd_card P subdiv hc layout side (dummyEnd tags side s))

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerDecode
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numeric decoding of shrinking endpoint owners

The old CD arc, role-edge type, subdivision and absolute lane are recovered
by quotient and remainder before any endpoint lookup. This identifies which
entries of the two rectangular owner tables are real and which are holes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Slots

open Compression Compression.PackingData Compression.SurvivingSlots

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- CD validity test on an original directed arc, independent of subdivision and type. -/
abbrev isCD (a : Arc V H Tag L d c) :=
  ¬ (P.thick (sourcePosition a) ∧ P.thick (sourcePosition (P.actual a)))

open SlotSchedule

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerAgreement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The physical endpoint owner stream for a selected layout

A dense original arc record stores the selected layout's three packed sites and
its CD indicator. With these input records and the four subdivision counts, the
native genuine and dummy workers compute the exact owner of every absolute
field in the shrinking directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners

open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule BurstRAM

variable {V H Tag L : Type*} {d c N J nL pad w : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- Column offsets of the three site words in the old arc record. -/
def roleOffset : PackedRole → ℕ
  | .a => 0
  | .b => 1
  | .d => 2

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandRoles
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute shrinking arc records and the selected role sites

The native demand pass reads a site-major old arc and writes in the
lane-minor old arc order of the surviving-slot compiler. The two orders are
permutations of all directed old slots, including parallel and zero-width slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandRAM

open Compression BurstRAM VPVNP.CompressorRecords.Shrink
open scoped Fin.CommRing

variable {w a g : ℕ}

/-- The demand worker's public inputs point to the old outgoing incidence and the shrink pass's
thickness, owner, assigned-bundle and target columns. -/
structure Inputs (p : Fin 11 → Word w) (shr : Fin 14 → Word w) (T : IncidenceDirectory w) : Prop where
  incidence : p 5 = T.actualOut
  thick : p 6 = shr 11
  owner : p 7 = shr 10
  assigned : p 8 = shr 12
  target : p 9 = shr 13

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the genuine old-arc inputs of the slot compiler

Starting with the previous level's incidence and the selected layout's placement
columns, scan every directed old port once. The output occupies four consecutive
words per absolute old-arc ID. The CD flag and selected role cells then have exactly
the types and indexing read by the genuine-slot worker.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandRAM

open Compression Compression.SurvivingSlots BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w a g : ℕ} (X : State a (packingLaneBits a g))

/-- The bijection that assigns each old arc its absolute directory index with the residual lane
as the least significant coordinate. -/
abbrev absoluteIndex := Slots.oldArcIndex X.packingData X.baseIndex (bitWordFinEquiv (Shrink.J a)) (bitWordFinEquiv g)

theorem count_eq : oldCount X = absoluteCount X := by
  have h := Fintype.card_congr ((BundleKeys.oldArcOrder X.baseIndex).symm.trans (absoluteIndex X))
  simpa using h

/-- The exact two data predicates consumed by the surviving-slot generator. -/
structure RoleColumns (layout : Bool) (base : ℕ) (m : Memory w) : Prop where
  cd : ∀ e, (m (base+4*(absoluteIndex X e).val+3)).val = if Slots.isCD X.packingData e then 1 else 0
  packed : ∀ (e : X.packingData.Motif) (r : PackedRole),
    (m (base+4*(absoluteIndex X e.val).val+SlotOwners.roleOffset r)).val =
      (SlotSchedule.siteIndex X.baseIndex (bitWordFinEquiv (Shrink.J a)) (bitWordFinEquiv g)
        (X.packingData.survivingRole layout r e)).val

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTermScores
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two layout counters on the stored motif terms

The dense term row has its repetition count at offset one and its vector of payload
coordinates starting at offset two. One pass visits all motif rows for a fixed role
and layout. Its native worker computes the supply width, including the selector bits.
Eight such passes are preceded by a two-cell clear and followed by one comparison
that writes the common layout into its level's cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermScores

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Instantiate the native single-row score accumulator with the term layout and axis operands. -/
def workerMachine (L : Tables w) (A : Axis w) := (template worker 0).instantiate w (params L A)

/-- Execute the successive axis-specific public tables, with the previous pass's memory
and a fresh row cursor at each pass boundary. -/
def runAxes (L : Tables w) (n : ℕ) : List (Axis w) → Memory w → Option (List (Report w))
  | [], _ => some []
  | A :: axes, m => do
    let rs ← runSegment (workerMachine L A).program 27 (some 0) m (List.replicate n [])
    let ts ← runAxes L n axes (after m (eventLog rs))
    return rs ++ ts

/-- Instantiate the native call that clears the two adjacent layout score counters. -/
def clearMachine (L : Tables w) := (template clearCode 1).instantiate w (fun _ => L.scoreBase)

/-- Instantiate the comparison call with the two-counter base and the destination level cell. -/
def compareMachine (L : Tables w) := compareTemplate.instantiate w ![L.scoreBase, L.levelCell]

/-- The scheduled clear, eight row passes, and level-cell write all execute the native
instruction tables. Only the row cursors are reset at the pass boundaries. -/
def run (L : Tables w) (n : ℕ) (axes : List (Axis w)) (m : Memory w) : Option (List (Report w)) := do
  let c ← execute (clearMachine L).program 7 ((clearMachine L).program.start 0) m []
  let rs ← runAxes L n axes (after m c.events)
  let m' := after (after m c.events) (eventLog rs)
  let d ← execute (compareMachine L).program 10 ((compareMachine L).program.start 0) m' []
  return c :: (rs ++ [d])

end CompressorRecords.TermScores

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoiceRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native RAM admission for a compressor motif

Appendix E scans the outer indices of Theorem 6.1 in supply-edge order. This
finite instruction table reads each coordinate as a full machine word, checks
its cap, stores the payload, and accumulates the cleared quadratic score. Both
valid and rejected prefixes can be embedded in larger native programs. For a
complete call the successful streams are exactly the encodings admitted by
the motif inequality. The complete call reads the repetition count from persistent state and
computes its cap and energy limit using fixed motif coefficients.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.MotifChoiceRAM

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM PrimedCounter.GuessWord
open scoped Fin.CommRing

variable {r k w d : ℕ}

theorem scaleFixed_length (dst src : Fin r) (n : ℕ) : (scaleFixed (k := k) dst src n).length ≤ 2*n.size+1 := by
  have digits (bs : List Bool) : (scaleDigits (k := k) dst src bs).length ≤ 2 * bs.length + 1 := by
    induction bs with
    | nil => simp [scaleDigits, Flow.length]
    | cons b bs ih => cases b <;> simp [scaleDigits, Flow.length] <;> omega
  simpa [scaleFixed] using digits (wordBits (⟨n,Nat.lt_size_self n⟩ : Word n.size))

/-- Constant instruction cost for a fixed motif. Only the binary lengths of the
fixed coefficients enter the bound, independently of the word size and of `u`. -/
theorem prepareBounds_length (d factor denominator : ℕ) :
    (prepareBounds d factor denominator).length ≤ 2*factor.size + 4*denominator.size + 10 := by
  have ha := scaleFixed_length (k := d) (low d 4) (low d 2) factor
  have hb := scaleFixed_length (k := d) (low d 3) (low d 4) denominator
  have hc := scaleFixed_length (k := d) (low d 5) (low d 1) denominator
  simp only [prepareBounds,Flow.length]; omega

end CompressorRecords.MotifChoiceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPayloadCall
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A native descriptor call from a stored repetition count

The persistent word gives the first payload address. Its predecessor holds
the repetition word computed for this motif. The call reads that word, sets
the bounds, admits the outer vector, and writes all of its supply coordinates.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PayloadWrite

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM
open MotifChoiceRAM
open scoped Fin.CommRing

variable {w n : ℕ}

open MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

/-- Only the word reader scales with the machine width. The threshold
preparation cost depends on the fixed binary motif coefficients. -/
theorem storedFuel_le (n w : ℕ) :
    storedFuel B n w ≤ n*(4*w+12) + 2*(B.scale*B.radius.num.natAbs).size +
      4*(MotifAdmission.denominator q).size + 20 := by
  have h := prepareBounds_length n (factor B) (denominator B)
  unfold storedFuel
  simp only [Nat.mul_add]
  dsimp only [factor,denominator] at h ⊢
  omega

end CompressorRecords.PayloadWrite

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermRecordScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordered native term-record scans for a compressor pass

Each motif has a contiguous input demand row and a disjoint output descriptor.
The scan threads the post-call memory into the next motif. Every legal outer
choice is therefore counted once and all emitted rows are still available to
the later score and slice scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermRecordScan

open BurstRAM MotifGrid MotifBlocks MotifConversion MotifSelector

variable {m d n w : ℕ}

/-- A dense or strided directory of demand rows followed by disjoint
descriptor rows is a concrete instance of the scan's address layout. -/
def strided (m d n w src dst srcStride termStride : ℕ)
    (hd : d ≤ srcStride) (hn : 2+n ≤ termStride)
    (hsep : src + m*srcStride ≤ dst) (hfit : dst + m*termStride < 2^w) :
    Layout m d n w := by
  let source (i : Fin m) : BurstRAM.Word w := Fin.ofNat _ (src+i.val*srcStride)
  let base (i : Fin m) : BurstRAM.Word w := Fin.ofNat _ (dst+i.val*termStride)
  have sup (i : Fin m) : src+i.val*srcStride + d ≤ dst := by
    have h := Nat.mul_le_mul_right srcStride (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at h
    omega
  have endFits (i : Fin m) : dst+i.val*termStride + 2+n < 2^w := by
    have h := Nat.mul_le_mul_right termStride (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at h
    omega
  have hs (i : Fin m) : (source i).val = src+i.val*srcStride :=
    Nat.mod_eq_of_lt (by have := sup i; omega)
  have hb (i : Fin m) : (base i).val = dst+i.val*termStride :=
    Nat.mod_eq_of_lt (by have := endFits i; omega)
  refine ⟨source,base,fun i => ?_,fun i => ?_,fun i j => Or.inl ?_,fun i j hne => ?_⟩
  · rw [hs]; exact (sup i).trans (by omega)
  · rw [hb]; exact endFits i
  · rw [hs,hb]; exact (sup j).trans (Nat.le_add_right ..)
  · rw [hb,hb]
    have step (i j : Fin m) (h : i.val < j.val) : i.val*termStride + 2+n ≤ j.val*termStride := by
      have h' := Nat.mul_le_mul_right termStride (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at h'
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · right; have := step i j h; omega
    · left; have := step j i h; omega

end CompressorRecords.TermRecordScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedTerms
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native term rows for the selected shrinking and refresh levels

Both kinds of level run a fixed demand/supply grid. The finite row family
below uses the original pass's choice at the actual motif or port block.
Consequently a successful scan writes the demand grid point, repetition
count and supply coordinates for that same branch. Its charged probes
depend on the number of motifs and fixed grid, while the local arithmetic
also depends on the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

open scoped Classical

namespace CompressorRecords.SelectedTerms

open Compression PairSimulation.LocalHistory MotifGrid MotifBlocks MotifSelector MotifConversion BurstRAM

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

variable {a g b n : ℕ} {X : State a g} {p : StatePass R X b n}

namespace Grid

variable (G : Grid k)

/-- Upper bound on the cost of scanning one motif, counting the five native calls and the probe
bound for one term row. -/
def charge : ℕ := 5 + TermRecordScan.probesPerRow G.block G.d G.e

end Grid

end CompressorRecords.SelectedTerms

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedScoreRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native selection of the actual shrinking layout

The two accumulators and the level's chosen-layout cell lie in the allocated
workspace. Each of eight coordinate passes visits the selected term rows in
motif order and reads the payload and repetition words directly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedScore

open Compression BurstRAM PairSimulation.LocalHistory ShrinkMotif TermScores
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- The coordinate number, layout side, and integer weight used by one of the eight
score-accumulation passes. -/
def axes (j : Fin 8) : Axis w :=
  let e := supplyOrder.entries j
  ⟨TermScores.word j.val, e.1, TermScores.word (MotifAdmission.weight relativeMass e.2)⟩

end CompressorRecords.SelectedScore

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshNewSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native writes of the refreshed endpoint and width tables

Each visit takes a bundle (new site) number as its persistent cursor. The bundle
order is old base vertex, port, residual lane. At a fixed local slot, one call
writes the translated incoming identifier, the inverse link and the actual
width. The expander's two fixed columns are indexed by port and expander slot.
The selected supply widths are indexed by the full site and expander slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.NewSlots

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.Refresh Compression.DegreeRefresh

variable {bits : ℕ}

/-- Write the two directed mate links and the outgoing width for the row. -/
def Row.update (p : Public bits) (m : Memory bits) (s : Row bits) : Memory bits :=
  writeMemory (writeMemory (writeMemory m (p 10 + s.src) s.dst) (p 11 + s.dst) s.src)
    (p 12 + s.src) s.width

/-- The native read and write events for one external, expander, or padding slot at the current
site. -/
def events (kind : Kind) (p : Public bits) (m : Memory bits) (b : W bits) : List (Event bits) :=
  let read := fun a : W bits => Event.read a (m a.val)
  let before := match kind with
    | .external => ticks 3 ++ [read (p 5 + b)] ++ ticks 2 ++ [read (p 6 + b)] ++ ticks 3
    | .expander =>
      let j := BinaryOp.mod.eval (BinaryOp.div.eval b (p 3)) (p 0)
      let e := j * p 1 + p 4
      ticks 14 ++ [read (p 7 + e)] ++ ticks 2 ++ [read (p 8 + e)] ++ ticks 7 ++
        [read (p 9 + (b * p 1 + p 4))] ++ ticks 8
    | .padding => ticks 24
  let s := row kind p m b
  before ++ ticks 2 ++ [.write (p 10 + s.src) s.dst] ++ ticks 2 ++
    [.write (p 11 + s.dst) s.src] ++ ticks 2 ++ [.write (p 12 + s.src) s.width] ++ ticks 2

section Graph

variable {V H L : Type} {n r D dH d₀ : ℕ}
variable (vertices : V ≃ Fin n) (lanes : L ≃ Fin r)

/-- Public constants common to the three scans. The whole interval of output
half-slot identifiers fits in the address word. -/
structure Dimensions (p : Public bits) (n D r dH d₀ : ℕ) : Prop where
  ports : (p 0).val = D
  expander : (p 1).val = dH
  degree : (p 2).val = d₀
  lanes : (p 3).val = r
  fits : n * D * r * d₀ ≤ 2 ^ bits

variable {p : Public bits} {m : Memory bits}
variable (hD : 1 < D) (hd : dH + 1 ≤ d₀) (dim : Dimensions p n D r dH d₀)

/-- Equality with the numbered graph record before writing the three cells. -/
def Represents (s : Row bits) (record : NewSlot V L D d₀) : Prop :=
  s.src.val = (arcs vertices lanes record.src).val ∧
    s.dst.val = (arcs vertices lanes record.dst).val ∧ s.width.val = record.width

open MotifGrid MotifBlocks MotifConversion SpectralGeometry

end Graph


/-- Select a row's write address, indexing the incoming column by destination and the other two
by source. -/
def Row.address (s : Row bits) (p : Public bits) : Column → W bits
  | .outgoing => p 10 + s.src
  | .incoming => p 11 + s.dst
  | .width => p 12 + s.src

/-- Select the row value to store in the outgoing-mate, incoming-mate, or width column. -/
def Row.value (s : Row bits) : Column → W bits
  | .outgoing => s.dst
  | .incoming => s.src
  | .width => s.width

/-- All read addresses are determined by the cursor and the public words. -/
def inputs (kind : Kind) (p : Public bits) (b : W bits) : List (W bits) :=
  match kind with
  | .external => [p 5 + b, p 6 + b]
  | .expander =>
    let j := BinaryOp.mod.eval (BinaryOp.div.eval b (p 3)) (p 0)
    let e := j * p 1 + p 4
    [p 7 + e, p 8 + e, p 9 + (b * p 1 + p 4)]
  | .padding => []

section Pass

variable {N : ℕ} (kind : Kind) (p : Public bits) (ref : Memory bits)

/-- Expected record at a source site, calculated in the input memory. -/
abbrev expected (i : Fin N) : Row bits := row kind p ref (word i.val)

/-- Output words of different rows and columns have distinct addresses. They
are disjoint from all inputs of the pass. -/
structure PassLayout (N : ℕ) : Prop where
  reads : ∀ (i j : Fin N) c a, a ∈ inputs kind p (word i.val) →
    a ≠ (expected kind p ref j).address p c
  writes : ∀ (i j : Fin N) c d,
    (expected kind p ref i).address p c = (expected kind p ref j).address p d → i = j ∧ c = d

/-- Every visited row is complete. Every memory word outside the visited
output cells has its original value, including words beyond the RAM range. -/
structure Prefix (N : ℕ) (m : Memory bits) (k : ℕ) : Prop where
  rows : ∀ (i : Fin N), i.val < k → ∀ c,
    m ((expected kind p ref i).address p c).val = (expected kind p ref i).value c
  frame : ∀ a, (∀ (i : Fin N), i.val < k → ∀ c, a ≠ ((expected kind p ref i).address p c).val) → m a = ref a

/-- Probe count of a native visit, before adding its call boundary. -/
def probeCount : Kind → ℕ
  | .external => 5
  | .expander => 6
  | .padding => 3

end Pass


end CompressorRecords.PortRefresh.NewSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAllSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# All actual incidence columns of a degree refresh

In increasing local-slot order, each native table visits all the new sites.
The scans share external memory. The incoming link is indexed by the target
half-slot, which can have a different local number on an expander arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.AllSlots

open BurstRAM PrimedStackRAM NewSlots
open Compression Compression.Refresh Compression.DegreeRefresh

variable {bits d N : ℕ}

section Sequence

variable (kind : Fin d → Kind) (pub : Fin d → Public bits)

/-- The expected incidence row for one local slot and site, computed from the reference memory
and that slot's public operands. -/
abbrev entry (ref : Memory bits) (k : Fin d) (i : Fin N) : Row bits :=
  expected (kind k) (pub k) ref i

/-- Native executions of consecutive slot scans. Each scan starts at site zero
with the actual external memory left by its predecessor. -/
inductive Runs (N : ℕ) : List (Fin d) → Memory bits → List (Report bits) → Prop where
  | nil (m) : Runs N [] m []
  | cons (k : Fin d) {ks m rs ts}
      (head : let M := (template (code (kind k)) 0).instantiate bits (pub k)
        runSegment M.program (1 + (code (kind k)).length) (some 0) m (List.replicate N []) = some rs)
      (tail : Runs N ks (after m (eventLog rs)) ts) : Runs N (k :: ks) m (rs ++ ts)

/-- The slot scans have disjoint inputs and outputs, and each output address identifies its
slot, site, and column uniquely. -/
structure Layout (ref : Memory bits) (N : ℕ) : Prop where
  reads : ∀ k j (i l : Fin N) c a, a ∈ inputs (kind k) (pub k) (word i.val) →
    a ≠ (entry kind pub ref j l).address (pub j) c
  writes : ∀ k j (i l : Fin N) c b,
    (entry kind pub ref k i).address (pub k) c = (entry kind pub ref j l).address (pub j) b →
      k = j ∧ i = l ∧ c = b

variable (ref : Memory bits)

/-- The memory agrees with the immutable input tables of every scan. -/
def Reads (m : Memory bits) (N : ℕ) : Prop :=
  ∀ k (i : Fin N) a, a ∈ inputs (kind k) (pub k) (word i.val) → m a.val = ref a.val

/-- Rows and frame of the visits for the listed slots. -/
structure Completed (initial final : Memory bits) (ks : List (Fin d)) (N : ℕ) : Prop where
  rows : ∀ k ∈ ks, ∀ (i : Fin N) c,
    final ((entry kind pub ref k i).address (pub k) c).val = (entry kind pub ref k i).value c
  frame : ∀ a, (∀ k ∈ ks, ∀ (i : Fin N) c, a ≠ ((entry kind pub ref k i).address (pub k) c).val) →
    final a = initial a

end Sequence

/-- The physical output arrays are those of the incidence-directory interface. -/
def words {dH d₀ : ℕ} (D r : ℕ) (I : Tables bits) (T : IncidenceDirectory bits)
    (c : RefreshSlot dH d₀) : Public bits :=
  ![word D, word dH, word d₀, word r, word (localCopy c), I.target, I.total,
    I.targetPort, I.reverseSlot, I.supply, T.actualOut, T.actualIn, T.width]

/-- Select the outgoing mate, incoming mate, or width column from the actual incidence
directory. -/
def columnBase (T : IncidenceDirectory bits) : Column → W bits
  | .outgoing => T.actualOut
  | .incoming => T.actualIn
  | .width => T.width

/-- Choose the destination slot for an incoming-column write and the source slot for
outgoing-mate and width writes. -/
def rowIndex (s : Row bits) : Column → W bits
  | .outgoing | .width => s.src
  | .incoming => s.dst

/-- Every source operand lies outside the three output regions. -/
def InputsApart (T : IncidenceDirectory bits) (kind : Fin d → Kind) (pub : Fin d → Public bits) (N : ℕ) : Prop :=
  ∀ k (i : Fin N) a, a ∈ inputs (kind k) (pub k) (word i.val) →
    ∀ c (j : W bits), j.val < N*d → a ≠ columnBase T c + j

/-- A memory address outside all three output regions. -/
def Outside (T : IncidenceDirectory bits) (extent addr : ℕ) : Prop :=
  ∀ c (j : W bits), j.val < extent → addr ≠ (columnBase T c + j).val

section Dyadic

open SpectralGeometry MotifConversion

variable {a g a₀ dH : ℕ} {K : Type*} [_root_.Field K] {c₁ c₂ : ℝ}
  (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH)
  (hdH : 0 < dH) (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock K (expanderSupply E hdH conn) (2^a₀) c₁ c₂)
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)
  (I : Tables bits) (T : IncidenceDirectory bits) (ref : Memory bits)

local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "Iₛ" => blockSupplyWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) E hdH conn F choice

/-- Contents of the inputs, including the selected motif's supply widths. -/
structure SourceTables : Prop where
  target : ∀ s, (ref (I.target + word (O s).val).val).val = (O (bundleTarget (splitSlots X) s)).val
  total : ∀ s, (ref (I.total + word (O s).val).val).val = ∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) s j
  targetPort : ∀ e : Fin (2^a) × Fin dH, (ref (I.targetPort + word (e.1.val*dH + e.2.val)).val).val =
    (E.reverse e).1.val
  reverseSlot : ∀ e : Fin (2^a) × Fin dH, (ref (I.reverseSlot + word (e.1.val*dH + e.2.val)).val).val =
    (E.reverse e).2.val
  supply : ∀ s (k : Fin dH), (ref (I.supply + word ((O s).val*dH+k.val)).val).val = Iₛ s.1 (s.2,k)

end Dyadic

end CompressorRecords.PortRefresh.AllSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleRank
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ranks of the CD pieces and the old thick wires in an absolute bundle

Appendix E collects two bounded lists at each packed bundle. The old arc label
distinguishes parallel wires. A CD piece is ranked by its old arc after
discarding the residual lane. A thick wire is ranked by its color and slot.
Translating either list to role-A lane zero preserves these comparisons, so
the native unsigned rank scan computes the numbers used in the shrinking step.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRank

open Compression Compression.PackingData Slots

variable {V H Tag L : Type} {d c N J : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- Numeric key of an absolute CD occurrence, independent of its residual lane. -/
def motifKey (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (m : P.Motif) :
    Fin (N * (J * (d * (2 ^ c * d)))) :=
  P.baseMotifIndex vertices tags (P.baseMotif m)

/-- Numeric key in the old thick-wire concatenation, in outgoing numbering. -/
def thickKey (a : P.ThickWire) : Fin (2 ^ c * d) :=
  finProdFinEquiv (bitWordFinEquiv c a.1.2.1, P.slotLabel a.1.2.2)

open BurstRAM

end CompressorRecords.BundleRank

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalNativeRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From the native placement scan to the ordered children of a site

The descriptor scan enumerates numerical identifiers in increasing order. The
local history reader restricts that same order to the placement fiber. Equality
of these lists keeps their indices aligned even when the placement is many to
one or its fiber is empty.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open NetworkKernel LocalHistory CompressorRecords BurstRAM
open scoped Fin.CommRing

variable {w : ℕ} {I J : Type}

theorem siteWord_injective (o : Order I) (fit : o.length ≤ 2 ^ w) :
    Function.Injective (siteWord w o) := by
  intro x y e
  apply o.entries.symm.injective
  apply Fin.ext
  simpa only [siteWord, Fin.val_ofNat, Nat.mod_eq_of_lt ((o.entries.symm x).isLt.trans_le fit),
    Nat.mod_eq_of_lt ((o.entries.symm y).isLt.trans_le fit)] using congrArg Fin.val e

/-- Each stored owner agrees with the placement on the represented old sites. -/
def RepresentsPlacement (old : Order I) (next : Order J) (place : I → J)
    (physical : Word w → Word w) : Prop :=
  ∀ u, physical (siteWord w old u) = siteWord w next (place u)

theorem encodedPlacement_represents (old : Order I) (next : Order J) (place : I → J)
    (ho : old.length ≤ 2 ^ w) (hn : next.length ≤ 2 ^ w) :
    RepresentsPlacement old next place
      (encodedPlacement (w := w) old.entries.symm next.entries.symm place) := by
  intro u
  apply Fin.ext
  rw [siteWord, encodedPlacement_eq _ _ _ ho hn, Equiv.symm_symm, Equiv.apply_symm_apply]
  exact (Nat.mod_eq_of_lt ((next.entries.symm _).isLt.trans_le hn)).symm

/-- The old identifiers in the order chosen by the site's local history reader. -/
def orderedIds (w : ℕ) (old : Order I) (P : I → Prop)
    (children : Order (Subtype P)) : List (Word w) :=
  List.ofFn fun j => siteWord w old (children.entries j).val

/-- The native identifier list equals the restricted order entry by entry. -/
theorem preimagePrefix_eq_orderedIds (old : Order I) (next : Order J) (place : I → J)
    (physical : Word w → Word w) (realizes : RepresentsPlacement old next place physical)
    (ho : old.length ≤ 2 ^ w) (hn : next.length ≤ 2 ^ w) (v : J)
    [Fintype {u // v = place u}] :
    preimagePrefix physical (siteWord w next v) old.length =
      orderedIds w old (fun u => v = place u) (old.restrict _) := by
  let P := fun u => v = place u
  let ord := old.restrict P
  apply (preimagePrefix_sorted physical _ ho).eq_of_mem_iff
  · apply List.sortedLT_ofFn_iff.mpr
    intro i j hij
    change (old.entries.symm (ord.entries i).val).val % (2 ^ w) <
      (old.entries.symm (ord.entries j).val).val % (2 ^ w)
    rw [Nat.mod_eq_of_lt ((old.entries.symm _).isLt.trans_le ho),
      Nat.mod_eq_of_lt ((old.entries.symm _).isLt.trans_le ho)]
    exact restrict_mono old P hij
  · intro x
    simp only [preimagePrefix, List.mem_filter, List.mem_map, List.mem_range,
      beq_iff_eq, orderedIds, List.mem_ofFn]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hv⟩
      let u := old.entries ⟨k, hk⟩
      have hcode : siteWord w old u = Fin.ofNat _ k := by simp [siteWord, u]
      have hu : v = place u := siteWord_injective next hn (hv.symm.trans ((hcode ▸ realizes u)))
      let child : Subtype P := ⟨u, hu⟩
      refine ⟨ord.entries.symm child, ?_⟩
      change siteWord w old (ord.entries (ord.entries.symm child)).val = _
      rw [Equiv.apply_symm_apply]
      exact hcode
    · rintro ⟨j, rfl⟩
      let child := ord.entries j
      exact ⟨⟨(old.entries.symm child.val).val, (old.entries.symm child.val).isLt, rfl⟩,
        (realizes child.val).trans (congrArg (siteWord w next) child.prop.symm)⟩

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the preimage directory of the chosen shrinking layout

Appendix E's third scan uses the owner column of the selected placement. The count
array starts with a native clear. The subsequent calls append each old position once,
leaving every packed site's immediate children in increasing old-site order. An
ordinal read uses the count address and the rectangular row address in the resulting
memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkPreimages

open BurstRAM Compression PrimedStackRAM
open PairSimulation.LocalHistory PairSimulation.TraversalRows
open scoped Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- Enumerate old positions by base vertex, color mask, slot label, tag, and residual lane, in
the order used by the preimage scan. -/
abbrev oldOrder : Order (Shrink.Old X.Base a g) := ⟨oldCount X, (Shrink.oldIndex X.baseIndex).symm⟩

/-- Map an old-position word to its packed owner in the chosen layout. A cursor beyond the old
positions maps to zero. -/
noncomputable abbrev place (layout : Bool) : Word w → Word w :=
  encodedPlacement (Shrink.oldIndex X.baseIndex) (Shrink.packedIndex X.baseIndex)
    (X.packingData.placement layout)

/-- The collector's old-site owner array is the first output column of the actual
shrinking scan. The remaining two arrays may occupy any later disjoint regions. -/
def params (shrink : Fin 14 → Word w) (counts rows : Word w) : Fin 6 → Word w :=
  ![Fin.ofNat _ (oldCount X), shrink 10, Fin.ofNat _ (newCount X), counts, Fin.ofNat _ (capacity a), rows]

variable {X} {shrink : Fin 14 → Word w} {counts rows : Word w}

variable (X)

/-- Enumerate the old positions assigned to a given packed site in the chosen layout, retaining
their original scan order. -/
noncomputable abbrev children (layout : Bool) (v : Shrink.Packed X.Base a g) :=
  (oldOrder X).restrict (fun u => v = X.packingData.placement layout u)

/-- Physical row counts and ordinal data words, in the restricted old-site order used
by the local history parser. -/
structure Directory (layout : Bool) (counts rows : Word w) (m : Memory w) : Prop where
  count : ∀ v : Shrink.Packed X.Base a g,
    (m (counts.val + (Shrink.packedIndex X.baseIndex v).val)).val = capacity a
  child : ∀ (v : Shrink.Packed X.Base a g) (j : Fin (children X layout v).length),
    (m (rows.val + (Shrink.packedIndex X.baseIndex v).val * capacity a + j.val)).val =
      (Shrink.oldIndex X.baseIndex ((children X layout v).entries j).val).val

open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

section Selected

open NetworkKernel MotifBlocks MotifGrid MotifConversion ShrinkMotif SurvivingSlots

variable {k R : Type*} [_root_.Field k] [CommRing R] {δ factor : ℝ} {b : ℕ}
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (κ : (parameterData B).Entry → R) (hκ : (parameterData B).IsSolution κ)
variable (ready : Ready (2^a) (Shrink.colors a) (2^b) δ) (s : X.ShrinkSelection B)

local notation "Y" => X.shrinkNext B ready s

theorem next_number (v : Shrink.Packed X.Base a g) :
    ((siteOrder Y).entries.symm (packedSiteEquiv v)).val = (Shrink.packedIndex X.baseIndex v).val := by
  change (bitWordFinEquiv g v.2.2).val + 2^g *
    ((bitWordFinEquiv (Shrink.J a) v.2.1).val + 2^(Shrink.J a) * (X.baseIndex v.1).val) = _
  rw [Shrink.packedIndex_val]
  simp only [Shrink.packedNumber, Shrink.lowNumber, Shrink.join, pow_add]
  ring

end Selected

end CompressorRecords.ShrinkPreimages

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDemandScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense demand vectors for the degree-refresh term reader

For each ordered tie, one native pass visits the old base vertex and residual
lane of every block. The selected segment column supplies the outgoing or
incoming width at that tie's local half-slot. The resulting contiguous array
is the input used by the motif term verifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.DemandScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM NewSlots
open Compression Compression.Refresh Compression.DegreeRefresh

variable {w N t : ℕ}

/-- The actual lists of native calls, in tie order and then block order. -/
inductive Runs (p : Fin t → Params w) (N : ℕ) : List (Fin t) → Memory w → List (Report w) → Prop where
  | nil (m) : Runs p N [] m []
  | cons (k : Fin t) {ks m rs ts}
      (head : let M := (template visit 0).instantiate w (p k)
        runSegment M.program 26 (some 0) m (List.replicate N []) = some rs)
      (tail : Runs p N ks (after m (eventLog rs)) ts) : Runs p N (k :: ks) m (rs ++ ts)

variable (p : Fin t → Params w) (ref : Memory w)

/-- Source width address for one tie pass and one finite block index. -/
def src (k : Fin t) (i : Fin N) := inputAddr (p k) (word i.val)
/-- Destination demand address for the same tie pass and block index. -/
def dst (k : Fin t) (i : Fin N) := outputAddr (p k) (word i.val)

/-- Source widths avoid every demand write, and the destination address determines the tie and
block uniquely. -/
structure Layout (N : ℕ) : Prop where
  reads : ∀ k j (i l : Fin N), src p k i ≠ dst p j l
  writes : ∀ k j (i l : Fin N), dst p k i = dst p j l → k = j ∧ i = l

/-- Completed cells for the passes preceding the current tie and the visited
block prefix of the current tie. Outside this set the initial memory is intact. -/
structure Saved (ref m : Memory w) (done : Fin t → Fin N → Prop) : Prop where
  rows : ∀ k i, done k i → m (dst p k i).val = ref (src p k i).val
  frame : ∀ addr, (∀ k i, done k i → addr ≠ (dst p k i).val) → m addr = ref addr

/-- One public table for each fixed role of the motif. -/
def words {D r t : ℕ} (ties : Fin t ≃ Tie D) (q : Fin 8 → W w) (out : W w)
    (k : Fin t) : Params w :=
  ![word r, word D, word (tieTarget (ties k)).val, word (tieSource (ties k)).val,
    word t, word k.val, if (ties k).1 then q 1 else q 7, out]

end CompressorRecords.PortRefresh.DemandScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native external descriptor construction from an old compressor state

The old outgoing slots index the width column directly. The old base table supplies a target
and a binary lane displacement per arc. Three scans with shared external memory gather the
actual widths, translate the base table into a bundle directory and write the two endpoint
segment tables. The resulting totals and segment rows refer to the same old state and the
same kernel intervals. The resource count includes all three scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh BurstRAM PrimedStackRAM RefreshRAM

variable {a g n bits : ℕ} (X : State a (a+g)) (base : X.Base × Fin (2^a) ≃ Fin n)

variable (p : Fin 8 → BurstRAM.Word bits) (lanes oldWidth target shift : BurstRAM.Word bits)

/-- Native reports, memory and geometric rows produced by the three external passes. -/
def ExternalReports (m : Memory bits) (fit : n * 2^g * 2^a ≤ 2^bits)
    (rg rd re : List (Report bits)) : Prop :=
    let B := n * 2^g
    let S := B * 2^a
    let ord := bundleOrder g base
    let gM := (template RefreshGather.gather 0).instantiate bits (gatherWords p lanes oldWidth)
    let dM := (template BundleDirectory.visit 0).instantiate bits (directoryWords p lanes target shift)
    let eM := (template RefreshRAM.visit 0).instantiate bits p
    let m₁ := after m (eventLog rg)
    let m₂ := after m₁ (eventLog rd)
    let m₃ := after m₂ (eventLog re)
    runSegment gM.program 24 (some 0) m (List.replicate S []) = some rg ∧
    runSegment dM.program 28 (some 0) m₁ (List.replicate B []) = some rd ∧
    runSegment eM.program 33 (some 0) m₂ (List.replicate S []) = some re ∧
    RAMBuckets.cost Report.probes (rg ++ rd ++ re) = 6 * B + 12 * S ∧
    AtCursor p S (graphInput (splitSlots X) ord (splitWidths X)) m₃ S ∧
    (∀ addr, outsideLevel p S addr → m₃ addr = m addr) ∧
    (∀ b, (cell p m₃ 4 (bundleWord ord fit b)).val =
      ∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) ∧
    ∀ e : DyadicArc X.Base (BitWord g) a,
      let i := idWord ord fit e
      let j := idWord ord fit (oldPortMatching (splitSlots X) (bitWordFinEquiv a) e)
      let r := outgoingRecord (splitSlots X) (bitWordFinEquiv a) (splitWidths X) e
      (cell p m₃ 5 i).val = r.offset ∧ (cell p m₃ 6 j).val = r.offset ∧ (cell p m₃ 7 j).val = r.width

/-- Existence of a complete deterministic external construction. -/
def ExternalExecution (m : Memory bits) (fit : n * 2^g * 2^a ≤ 2^bits) : Prop :=
  ∃ rg rd re, ExternalReports X base p lanes oldWidth target shift m fit rg rd re

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPrepare
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the external fields and internal demands of a refresh

The initial state is the shared six-column incidence directory. The three external passes
produce both ends of every segment. The fixed ordered ties then copy the appropriate
outgoing or incoming width into a contiguous demand record at each port block. No term
selection or payload assignment precedes this construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh RefreshRAM NewSlots

variable {a g bits t : ℕ} (X : State a (a+g)) (T : IncidenceDirectory bits)
  (q : Fin 8 → BurstRAM.Word bits) (out : BurstRAM.Word bits) (ties : Fin t ≃ Tie (2^a))

local notation "V" => Fintype.card X.Base
local notation "B" => V * 2^g
local notation "N" => V * 2^a * 2^g
local notation "S" => N * 2^a

/-- Four native passes in their shared-memory execution order. -/
def PrepareRun (lanes : BurstRAM.Word bits) (fit : S ≤ 2^bits)
    (m m' : Memory bits) (reports : List (Report bits)) : Prop :=
  ∃ rg rd re ds,
    ExternalReports X (IncidenceDirectory.baseOrder X) q lanes T.width T.baseOut T.shift m fit rg rd re ∧
    let ext := after (after (after m (eventLog rg)) (eventLog rd)) (eventLog re)
    DemandScan.Runs (DemandScan.words (r := 2^g) ties q out) B (List.finRange t) ext ds ∧
      m' = after ext (eventLog ds) ∧ reports = (rg ++ rd ++ re) ++ ds

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshSupplyScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the chosen supply widths of every refresh block

A term record stores its grid row, repetition count, and integer payload widths in
port/expander-slot order. The internal arcs in the degree refresh have additional selector
fields, one per repetition. This pass reads the chosen term at the source's block and
writes the total width to the supply column in the site order used by the slot emitter.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.SupplyScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.Refresh Compression.DegreeRefresh NewSlots
open scoped Fin.CommRing

variable {bits : ℕ}

/-- The seven supply-scan operands give port and lane counts, expander degree, term base and
stride, selector width, and supply base. -/
def params (D R h : ℕ) (termBase : BurstRAM.Word bits) (stride selectors : ℕ)
    (supplyBase : BurstRAM.Word bits) : Fin 7 → BurstRAM.Word bits :=
  ![word D,word R,word h,termBase,word stride,word selectors,supplyBase]

end CompressorRecords.PortRefresh.SupplyScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A complete motif pass of the fixed native program

The native RAM starts at ordinal zero and returns the successor on every
admitted row. Its execution on a list of row tapes has the same final memory
as the five-call descriptor scan. Disjoint term rows preserve all demand
inputs as well as the descriptors already written.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM PrimedInputRAM TermRecordScan MotifGrid MotifBlocks MotifConversion MotifSelector
open scoped Fin.CommRing

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {m d n w : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S)

/-- Any successful call at a valid row ordinal returns its successor and
preserves every demand input and every cell outside that row's descriptor.
This includes the dispatch frame when it is allocated outside the term rows. -/
theorem call_frame (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∃ K : ℕ, ∀ m M w, K+4*Nat.clog 2 (M+1) ≤ w → ∀ (L : Layout m d n w) addr,
      Addresses L addr → ∀ (demand : Fin m → D → ℕ), (∀ i e, demand i e ≤ M) →
      ∀ cap, budget B d n w M ≤ cap → ∀ mem, Inputs order L demand mem →
      ∀ (i : Fin m) (bits : List Bool) (rep : Report w),
        let T := program B order supply addr
        execute T cap (T.start (i.val : BurstRAM.Word w)) mem bits = some rep →
        rep.result = some ((i.val+1 : ℕ) : BurstRAM.Word w) ∧ Inputs order L demand (after mem rep.events) ∧
          (∀ x, L.Outside i x → after mem rep.events x = mem x) ∧ rep.probes ≤ probesPerRow B d n ∧
          rep.events.length < budget B d n w M := by
  obtain ⟨K,hw⟩ := row_ready B order supply hp hq
  refine ⟨K,fun m M w hW L addr ha demand hD cap hc mem hin i bs r hr => ?_⟩
  have he := hw m M w hW L addr ha demand hD cap hc mem hin i bs
  dsimp only at he
  rw [hr] at he
  cases ho : TermRecord.run B order supply (L.source i) (L.base i) mem (prepFuel (p := p) d M) bs with
  | none => rw [ho] at he; cases he
  | some old =>
    rw [ho] at he
    cases he with | some h => exact ⟨h.cursor,h.inputs,h.frame,h.probes,h.steps⟩

/-- The local resource bound applies to each reset call even when the full
segment runs with a larger instruction cap. -/
theorem scan_site_bound (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∃ K : ℕ, ∀ m M w, K+4*Nat.clog 2 (M+1) ≤ w → ∀ (L : Layout m d n w) addr,
      Addresses L addr → ∀ (demand : Fin m → D → ℕ), (∀ i e, demand i e ≤ M) →
      ∀ (mem : Memory w), Inputs order L demand mem → ∀ cap, budget B d n w M ≤ cap →
      ∀ (tapes : Fin m → List Bool) (rs : List (Report w)),
        runSegment (program B order supply addr) cap (some 0) mem (List.ofFn tapes) = some rs →
        ∀ r ∈ rs, r.events.length < budget B d n w M := by
  obtain ⟨K,hw⟩ := row_ready B order supply hp hq
  refine ⟨K,fun m M w hW L addr haddr demand hD mem hin cap hcap tapes rs hr => ?_⟩
  let ids := List.finRange m
  have sync := paired B order supply (hw m M w hW L addr haddr demand hD cap hcap) tapes ids 0
    (ordinal_order m) mem hin
  have he : runSegment (program B order supply addr) cap (some ((0 : ℕ) : BurstRAM.Word w)) mem (ids.map tapes)
      = some rs := by simpa only [ids,Nat.cast_zero,← List.ofFn_eq_map] using hr
  rw [he] at sync
  cases ho : walk B order supply L (prepFuel (p := p) d M) tapes ids mem with
  | none => rw [ho] at sync; cases sync
  | some os => rw [ho] at sync; cases sync with | some h => exact h.sites

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAdmitted
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The native term choices of a degree refresh

Each port block's dense demand vector is read from its generated record. A single native
call at the block ordinal selects a fixed grid row, computes the repetition count and checks the admitted
supply payload. The successful bit streams biject with the actual branch choices of the
refresh. The width threshold is fixed before the number of blocks or the old widths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry MotifConversion
open NewSlots RefreshRAM
open scoped Fin.CommRing

variable {a a₀ g dH t bits : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH) (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K') (ties : Fin t ≃ Tie (2^a))

/-- A sufficient word-width constant for this fixed motif, independent of the old state
and the number of its port blocks. -/
noncomputable def termConstant := (TermWorker.scan_native F ties finProdFinEquiv.symm
  (fun _ => zero_lt_one) massPos).choose

variable (X : State a (a+g)) (q : Fin 8 → BurstRAM.Word bits)
  (demandBase termBase : BurstRAM.Word bits) (stride : ℕ)

local notation "B" => Fintype.card X.Base * 2^g
local notation "D" => 2^a
local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X)

/-- Tightly packed input rows and arbitrarily strided output records, both in block order. -/
def termRows (wide : 2+D*dH ≤ stride) (sep : demandBase.val+B*t ≤ termBase.val)
    (room : termBase.val+B*stride < 2^bits) :=
  TermRecordScan.strided B t (D*dH) bits demandBase.val termBase.val t stride le_rfl wide sep room

variable (wide : 2+2^a*dH ≤ stride) (sep : demandBase.val + Fintype.card X.Base * 2^g * t ≤ termBase.val)
  (room : termBase.val + Fintype.card X.Base * 2^g * stride < 2^bits)

/-- The concrete choice stream supplied to the block's nondeterministic calls. -/
noncomputable def blockTapes (choice : DyadicRefreshChoice X E hdH conn F) (bits : ℕ) (i : Fin B) :=
  let s := (DemandScan.blocks X).symm i
  TermRecordScan.tape F finProdFinEquiv.symm (demand s) bits (choice s).val

/-- The same fixed native program serves every block ordinal. -/
noncomputable abbrev termRun (cap : ℕ) (tapes : Fin B → List Bool) (m : Memory bits) :=
  runSegment (TermWorker.program F ties finProdFinEquiv.symm (termAddresses demandBase termBase stride t)) cap
    (some 0) m (List.ofFn tapes)

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshExpanderROM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initializing the fixed expander incidence table

The fixed expander supplies one finite schedule row per outgoing port and
local slot. Each row carries the port and local slot of its reverse edge as
public words. A native call writes the two columns read by the degree-refresh
slot writer. These public values depend only on the expander.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.ExpanderROM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM NewSlots SpectralGeometry

variable {w D dH : ℕ}

variable (E : RegularArcGraph (Fin D) dH) (I : AllSlots.Tables w)

/-- Public schedule data for the edge with row-major ID `i`. -/
def words (i : Fin (D*dH)) : Fin 5 → W w :=
  let target := E.reverse (finProdFinEquiv.symm i)
  ![word i.val,word target.1.val,word target.2.val,I.targetPort,I.reverseSlot]

/-- The report of one fixed expander row, including its two writes and the next edge ordinal. -/
def report (i : Fin (D*dH)) : Report w :=
  ⟨events (words E I i),some (word i.val + 1)⟩

/-- Execute each hardwired row from the state and memory returned by the
previous call, collecting the actual reports. -/
def runRows : Option (W w) → Memory w → List (Fin (D*dH)) → Option (List (Report w))
  | _, _, [] => some []
  | none, _, _::_ => none
  | some state, m, i::is =>
    let M := (template put 0).instantiate w (words E I i)
    match execute M.program 12 (M.program.start state) m [] with
    | none => none
    | some r => (runRows r.result (after m r.events) is).map (r :: ·)

/-- The values in the two cells are the actual port and slot of the reverse
edge, at exactly the addresses used by the slot writer. -/
structure Ready (m : Memory w) : Prop where
  targetPort : ∀ e : Fin D × Fin dH, (m (I.targetPort + word (e.1.val*dH+e.2.val)).val).val = (E.reverse e).1.val
  reverseSlot : ∀ e : Fin D × Fin dH, (m (I.reverseSlot + word (e.1.val*dH+e.2.val)).val).val = (E.reverse e).2.val

end CompressorRecords.PortRefresh.ExpanderROM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshBaseOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the base slots at lane zero

In a lifted slot graph the target of an outgoing slot at lane zero contains the destination
base vertex, its incoming slot, and the displacement. Appendix E uses one scan of these
slots to emit both base incidence tables and the displacement table of the next level.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BaseOutput

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression IncidenceDirectory
open CursorRAM (encode)

variable {w a l : ℕ} (T : IncidenceDirectory w) (X : State a l)

/-- Persistent state is the next base slot. The fixed public parameters give the two
radices and the addresses of the one input and three output columns. -/
def params (T : IncidenceDirectory w) (a l : ℕ) : Fin 6 → Word w :=
  ![encode w (2^a), encode w (2^l), T.actualOut, T.baseOut, T.baseIn, T.shift]

variable (p : Fin 6 → Word w)

/-- Slots already visited in the lane-zero pass, indexed by the source.
The inverse column is indexed by the matched destination. -/
structure Prefix (m : Memory w) (k : ℕ) : Prop where
  actual : T.ActualColumns X m
  rows : ∀ e, (baseOrder X e).val < k →
    m (T.baseOut + basePort X e).val = basePort X (X.slots.base.target e) ∧
    m (T.baseIn + basePort X (X.slots.base.target e)).val = basePort X e ∧
    m (T.shift + basePort X e).val = encode w (bitWordFinEquiv l (X.slots.displacement e)).val

/-- A memory address disjoint from all three written base columns. -/
def Outside (addr : ℕ) : Prop :=
  ∀ j : Word w, j.val < baseCount X →
    addr ≠ (T.baseOut+j).val ∧ addr ≠ (T.baseIn+j).val ∧ addr ≠ (T.shift+j).val

end CompressorRecords.BaseOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshFinish
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Completing a degree refresh from its selected term records

The selected payloads and repetition headers determine all expander widths. The fixed
expander table then gives their endpoint slots. The actual incidence scans consume those
fields and the retained external bundle directory, and the lane-zero scan recovers the base
slots of the chosen next state. Each stage receives the preceding stage's physical memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Finish

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry NewSlots

variable {bits a a₀ g dH : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)
  (q : Fin 8 → W bits) (termBase : W bits) (stride : ℕ) (I : AllSlots.Tables bits)
  (T : IncidenceDirectory bits)

local notation "Y" => dyadicRefreshNext X E hdH conn F hD hd choice
local notation "N" => Fintype.card X.Base * 2^a * 2^g
local notation "kind" => (fun k : Fin (2^a₀) => kindOf (Equiv.symm (refreshSlots hd) k))
local notation "pub" => (fun k : Fin (2^a₀) => AllSlots.words (2^a) (2^g) I T (Equiv.symm (refreshSlots hd) k))
local notation "supplyPub" => SupplyScan.params (2^a) (2^g) dH termBase stride F.selectorBits I.supply

/-- An address outside the supply, expander, actual incidence and base incidence writes. -/
structure Outside (addr : ℕ) : Prop where
  supply : SupplyScan.Outside supplyPub (N*dH) addr
  rom : ROMOutside I (2^a*dH) addr
  actual : AllSlots.Outside T (N*2^a₀) addr
  base : BaseOutput.Outside T Y addr

/-- The segment and supply input columns survive until consumed, and the seven
segment columns remain accessible for the refresh kernel after all writes. -/
structure Layout : Prop where
  targetBase : I.target = q 2
  totalBase : I.total = q 4
  dims : AllSlots.Fits (a₀ := a₀) X bits
  supplyApart : SupplyScan.Apart supplyPub (N*dH)
  romRegions : ExpanderROM.Regions I (2^a*dH)
  romSupply : ∀ j : W bits, j.val < N*dH → ROMOutside I (2^a*dH) (I.supply+j).val
  incidence : T.Layout Y
  slotReads : AllSlots.InputsApart T kind pub N
  segments : ∀ c : Fin 8, c ≠ 0 → ∀ j : W bits, j.val < N*2^a →
    Outside X E hdH conn F hD hd choice termBase stride I T (q c+j).val

/-- The four stages' individual executions, together with their order in the common
report list. The ROM report is indexed by the fixed outgoing expander edge. -/
def Run (initial : Memory bits) (reports : List (Report bits)) : Prop :=
  ∃ ss es os bs,
    let m₁ := after initial (eventLog ss)
    let m₂ := after m₁ (eventLog es)
    let m₃ := after m₂ (eventLog os)
    reports = ss ++ es ++ (os ++ bs) ∧
    runSegment ((template SupplyScan.visit 0).instantiate bits supplyPub).program 34
      (some 0) initial (List.replicate (N*dH) []) = some ss ∧
    ExpanderROM.runRows E I (some 0) m₁ (List.finRange (2^a*dH)) = some es ∧
    AllSlots.Runs kind pub N (List.finRange (2^a₀)) m₂ os ∧
    runSegment ((template BaseOutput.visit 0).instantiate bits (BaseOutput.params T a₀ g)).program
      29 (some 0) m₃ (List.replicate (BaseOutput.baseCount Y) []) = some bs

end CompressorRecords.PortRefresh.Finish

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed allocation of one degree-refresh level

Seven equal-capacity segment columns are followed by dense demands, strided terms,
selected expander supplies, the two fixed expander columns, and the next state's six
incidence columns. The one-past-the-end word count bounds the complete allocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Allocation

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry NewSlots

namespace Plan

variable (P : Plan)

/-- The bundle-target, total-width, expander-target, reverse-slot, and supply pointers passed
to the actual-slot scans. -/
def inputs (bits : ℕ) : AllSlots.Tables bits :=
  ⟨P.scratch bits 2,P.scratch bits 4,word P.targetPort,word P.reverseSlot,word P.supply⟩

/-- The six output incidence pointers at consecutive column-capacity intervals starting at
`next`. -/
def output (bits : ℕ) : IncidenceDirectory bits :=
  let col := fun k => word (P.next + k*P.capacity)
  ⟨col 0,col 1,col 2,col 3,col 4,col 5⟩

/-- The scratch bases satisfy the external pass's common-capacity region convention. -/
theorem scratch_regions {bits : ℕ} (room : P.stop ≤ 2^bits) (pos : 0 < P.capacity) :
    RefreshRAM.Regions (P.scratch bits) P.segments := by
  have upto : P.demand < 2^bits := by
    dsimp only [stop,next,reverseSlot,targetPort,supply,term] at room; omega
  apply RefreshRAM.Regions.packed (P.scratch bits) (base := P.start) (n := P.segments) upto.le
  intro c hc
  have hk : (c.val-1)*P.segments ≤ 7*P.segments := Nat.mul_le_mul_right _ (by have := c.isLt; omega)
  rw [scratch,ite_eq_right hc]
  exact Nat.mod_eq_of_lt (by dsimp only [demand] at upto; omega)

end Plan

end CompressorRecords.PortRefresh.Allocation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPrepareAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing a refresh in its packed allocation

The six old incidence columns end before the seven new scratch columns. The gather reads
a permutation of the old actual slots and the directory reads the two old base columns.
The demand table and every strided term record begin after the last scratch column.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Allocation

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh
open NewSlots

variable {bits a g : ℕ}

variable (X : State a (a+g)) (T : IncidenceDirectory bits) (a₀ dH t stride start : ℕ)

local notation "P" => plan X a₀ dH t stride start
local notation "Q" => Plan.scratch P bits
local notation "L" => (word (bits := bits) (2^g))
local notation "V" => Fintype.card X.Base
local notation "B" => V*2^g
local notation "N" => V*2^a*2^g
local notation "S" => N*2^a

/-- The exact inputs for `prepare_demands` and the term reader. The term row intervals
are disjoint from all segment descriptors, so their native writes preserve the endpoints. -/
structure PrepareLayout : Prop where
  degree : (Q 0).val = 2^a
  lanes : (L).val = 2^g
  regions : RefreshRAM.Regions Q S
  directory : BundleDirectory.Layout (directoryWords Q L T.baseOut T.shift) (V*2^a) (2^g)
  gather : RefreshGather.SourcesDisjoint (gatherWords Q L T.width) S
  baseApart : baseOutsideGather X (IncidenceDirectory.baseOrder X) Q T.baseOut T.shift
  demandRoom : (word (bits := bits) (P).demand).val+B*t ≤ 2^bits
  demandApart : demandApart (t := t) X Q (word (P).demand)
  demandTerm : (word (bits := bits) (P).demand).val+B*t ≤ (word (bits := bits) (P).term).val
  termRoom : (word (bits := bits) (P).term).val+B*stride < 2^bits
  termApart : ∀ c : Fin 8, c ≠ 0 → ∀ j : W bits, j.val < S → ∀ b : Fin B,
    (Q c+j).val < (word (bits := bits) ((P).term+b.val*stride)).val

end CompressorRecords.PortRefresh.Allocation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native construction of a complete degree-refresh level

The sole data input is a represented old incidence directory. On each legal branch, the
program prepares both segment endpoints, reads the block demands, chooses admitted terms,
installs their supply widths and builds the next six incidence columns. All arrays use
the packed allocation, with a single end-address bound. The same final memory retains the
individual demands, selected grid rows, repetition counts and payload coordinates used by
the local history tests.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Build

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry MotifConversion
open NewSlots RefreshRAM Allocation

variable {bits a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (T : IncidenceDirectory bits) (start stride : ℕ)

local notation "P" => plan X a₀ dH t stride start
local notation "Q" => Plan.scratch P bits
local notation "sourceBase" => word (bits := bits) (Plan.demand P)
local notation "termBase" => word (bits := bits) (Plan.term P)
local notation "frame" => PrepareLayout X T a₀ dH t stride start

/-- One full execution, segmented at its preparation, term selection and output stages.
The term bits belong to the selected mathematical branch in physical block order. -/
def Run (cap : ℕ) (L : frame) (m : Memory bits) (rs : List (Report bits)) : Prop :=
  ∃ pre terms post,
    let m₁ := after m (eventLog pre)
    let m₂ := after m₁ (eventLog terms)
    rs = (pre ++ terms) ++ post ∧
    PrepareRun X T Q sourceBase ties (word (2^g)) L.regions.fits m m₁ pre ∧
    termRun E hdH conn F ties X sourceBase termBase stride cap (blockTapes E hdH conn F X choice bits) m₁ = some terms ∧
    Finish.Run X E hdH conn F hD hd choice termBase stride ((P).inputs bits) ((P).output bits) m₂ post

end CompressorRecords.PortRefresh.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshLevelRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online row planners for a complete degree refresh

The old base-vertex and residual-lane counts, allocation start, and three
input incidence pointers are expressions over the current level header. The
port degrees, motif strides, role order and expander are fixed for a block.
Every worker's stop cursor and public bank are computed in the planner
before dispatch, in the order used by the native refresh proofs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.LevelRecipe

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry PhaseRecipe NewSlots

variable (s : Shape) (I : Input)

variable {s} (tags : Tags) (hd : s.dH+1 ≤ s.degree)

variable {termPorts G : ℕ}
  (E : RegularArcGraph (Fin s.ports) s.dH) (tieOrder : Fin s.ties ≃ Tie s.ports)
  (termBank : (Fin 4 → Expr) → Fin termPorts → Expr)

variable {w g : ℕ} (C : Context w)

/-- Meaning of the six dynamic expressions. The rest of the row values
follow from these six input words and the fixed template. -/
structure Describes (X : State s.a (s.a+g)) (start : ℕ) (old : IncidenceDirectory w) : Prop where
  start_eq : C.eval I.start = word start
  vertices_eq : C.eval I.vertices = word (Fintype.card X.Base)
  lanes_eq : C.eval I.lanes = word (2^g)
  oldOut_eq : C.eval I.oldOut = old.baseOut
  oldShift_eq : C.eval I.oldShift = old.shift
  oldWidth_eq : C.eval I.oldWidth = old.width

variable (X : State s.a (s.a+g)) (start : ℕ) (old : IncidenceDirectory w)
local notation "P" => Allocation.plan X s.a₀ s.dH s.ties s.stride start

/-- Correspondence of the computed addresses with the packed allocation
used by the descriptor correctness proof. Word reduction is valid at every
intermediate arithmetic operation. -/
structure Addresses (p : Allocation.Plan) : Prop where
  sites_eq : C.eval (sites s I) = word p.sites
  blocks_eq : C.eval (blocks I) = word p.blocks
  segments_eq : C.eval (segments s I) = word p.segments
  capacity_eq : C.eval (capacity s I) = word p.capacity
  demand_eq : C.eval (demandStart s I) = word p.demand
  term_eq : C.eval (termStart s I) = word p.term
  supply_eq : C.eval (supplyStart s I) = word p.supply
  target_eq : C.eval (targetPort s I) = word p.targetPort
  reverse_eq : C.eval (reverseSlot s I) = word p.reverseSlot
  output_eq : C.eval (outputStart s I) = word p.next
  stop_eq : C.eval (allocationStop s I) = word p.stop
  scratch_eq : ∀ i, C.eval (scratch s I i) = p.scratch w i
  column_eq : ∀ i, C.eval (column s I i) = (p.output w).column i

/-- The exclusive natural cursor bound for a native stage, computed from the incoming state and
the level allocation. -/
def Stage.limit : Stage s → ℕ
  | .gather | .offsets => (P).segments
  | .bundles | .slot _ => (P).sites
  | .demand _ | .term => (P).blocks
  | .supply => (P).sites * s.dH
  | .rom i => i.val+1
  | .base => Fintype.card X.Base * s.ports * s.degree

/-- The public words consumed by the already checked native worker proofs. -/
def Stage.nativeBank (termWords : (Fin 4 → W w) → Fin termPorts → W w) :
    (j : Stage s) → Fin (j.arity termPorts) → W w
  | .gather => gatherWords ((P).scratch w) (word (2^g)) old.width
  | .bundles => directoryWords ((P).scratch w) (word (2^g)) old.baseOut old.shift
  | .offsets => (P).scratch w
  | .demand k => DemandScan.words (r := 2^g) tieOrder ((P).scratch w) (word (P).demand) k
  | .term => termWords ![word (P).demand,word s.ties,word (P).term,word s.stride]
  | .supply => SupplyScan.params s.ports (2^g) s.dH (word (P).term) s.stride s.selectors (word (P).supply)
  | .rom i => ExpanderROM.words E ((P).inputs w) i
  | .slot k => AllSlots.words s.ports (2^g) ((P).inputs w) ((P).output w) ((refreshSlots hd).symm k)
  | .base => BaseOutput.params ((P).output w) s.a₀ g

open MotifConversion

end CompressorRecords.PortRefresh.LevelRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshMapOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operand slices of the degree-refresh map

The two old half-wires are stored independently at the child node. The
two external payloads and the internal expander halves belong to its parent
node. Both ends of an external segment use the prefix offset in the original
outgoing bundle, even when port translation permutes the incoming slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshMapOperands

open Compression Compression.Refresh Compression.DegreeRefresh NetworkKernel
open PairSimulation PairSimulation.NodeArguments PairSimulation.LocalHistory
open scoped Fin.CommRing

variable {a b l w : ℕ}

variable (X : State a (a+l)) (p : (X.Base × BitWord l) × Fin (2^a))
local notation "G" => splitSlots X
local notation "port" => bitWordFinEquiv a
local notation "widths" => groupedWidths port (splitWidths X)
local notation "matchOld" => oldPortMatching G port

variable {dH : ℕ} (P : SlotGraph (Fin (2^a)) dH) (hD : 1 < 2^a) (hd : dH+1 ≤ 2^b)
  (internal : X.Base × BitWord l → Fin (2^a) × Fin dH → ℕ)

local notation "Y" => newState X P hD hd internal

/-- Extracts the selected port's expander supply half from the refreshed half-wire assignment. -/
noncomputable abbrev supplyArg (z : (Y).network.Half (promotedSites p)) :=
  supplyHalf (R := ℤ) (bundleTarget G) widths Prod.fst (fun e ↦ (P.target e).1)
    (fun s e ↦ Fin (2^internal s e)) (2^b-(dH+1)) p (newHalf X p P hD hd internal z)

/-- Builds the selected port's demand input from the incoming half-wire assignment and the
external segments of the refreshed assignment. -/
noncomputable abbrev demandArg (old : X.network.Half (oldSite X p))
    (new : (newState X P hD hd internal).network.Half (promotedSites p)) :=
  portInput (R := ℤ) (matchOld) widths p.1 p.2 (oldHalf X p old)
    (segments X p P hD hd internal new)

end CompressorRecords.RefreshMapOperands

namespace CompressorRecords.RefreshMapOperands

open Compression Compression.Refresh Compression.DegreeRefresh PairSimulation PairSimulation.NodeArguments
open PairSimulation.LocalHistory MapLookup MotifSelector MotifEntry MotifConversion
open scoped Fin.CommRing

section Selected
set_option maxHeartbeats 1000000

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) {g w : ℕ}
variable (X : State S.portExponent (S.portExponent+g))
variable (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)

local notation "P" => S.graph.toSlotGraph
local notation "hD" => S.port_order
local notation "hd" => And.right S.degree_bounds
local notation "internal" => blockSupplyWidths (splitSlots X) (bitWordFinEquiv _) (splitWidths X)
  S.graph (Nat.two_pow_pos _) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh choice

variable (p : (X.Base × BitWord g) × Fin (2^S.portExponent))
  (old : X.network.Half (oldSite X p))
  (new : (dyadicRefreshNext X S.graph (Nat.two_pow_pos _) (And.left (S.port_bound.connected_and_pos S.port_order))
    B.refresh S.port_order S.degree_bounds.2 choice).network.Half (promotedSites p))

/-- The exact input of the single motif map at the refreshed port, from the
independent old and new node halves. -/
noncomputable def entryInput : EntryInput B.refresh :=
  ⟨blockDemandWidths (splitSlots X) (bitWordFinEquiv _) (splitWidths X) p.1,
    (choice p.1).val, p.2, demandArg X p P hD hd internal old new,
    supplyArg X p P hD hd internal new⟩

end Selected

end CompressorRecords.RefreshMapOperands

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the port-local coefficient from a constructed refresh

At the local port, both segment lookups use the same site/port index. The incoming table
already contains the source ordering's offset. Reading the two independent half-words at
these stored intervals supplies the diagonal tests and all external halves of the two
ordered families of ties. The dense demand and selected payload rows determine the
arguments of the scalar-index map for the actual kernel.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Readback

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open NetworkKernel WireTensor MotifConversion NewSlots RefreshRAM

variable {bits a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (q : Fin 8 → W bits) (m : Memory bits)

local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "D" => 2^a
local notation "S" => Fintype.card X.Base * D * 2^g * D

/-- Numerical width and offset of one incident external segment. The direction is local
to the port, so the incoming read needs no inverse translation. -/
def interval (fit : S ≤ 2^bits) (outgoing : Bool) (e : DyadicArc X.Base (BitWord g) a) : ℕ × ℕ :=
  let i := idWord O fit e
  if outgoing then ((cell q m 1 i).val,(cell q m 5 i).val)
  else ((cell q m 7 i).val,(cell q m 6 i).val)

variable (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH) (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K') (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀)
  (choice : DyadicRefreshChoice X E hdH conn F) (ties : Fin t ≃ Tie (2^a)) (start stride : ℕ)

/-- Read the selected payload vector without any search through a finite enumeration. -/
def payload (base : W bits) (s : X.Base × BitWord g) (e : Fin D × Fin dH) : ℕ :=
  (m ((SupplyScan.recordBase X base stride s).val + 2 + (finProdFinEquiv e).val)).val

end CompressorRecords.PortRefresh.Readback

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshArgumentPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the refresh argument bank from level and traversal addresses

The two node numbers, their common site ordinal, the private arena and the old inverse
column are traversal inputs. The segment and term heads and the next incidence columns
are evaluated from the same packed level plan used by the native refresh builder. Its
interval frame preserves the old incidence columns through the complete execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.OperandInputs

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh NewSlots PhaseRecipe SpectralGeometry
open PairSimulation.NodeArguments RefreshMapOperands

/-- Builds the child and parent operand records from the traversal addresses and the scratch,
incidence, demand and term columns of the refresh level. -/
def fromLevel (s : LevelRecipe.Shape) (L : LevelRecipe.Input) (J : Traversal) : Input :=
  let q := LevelRecipe.scratch s L
  ⟨⟨J.arena,J.stride,J.child,J.site,J.oldIn,L.oldWidth⟩,
    ⟨J.arena,J.stride,J.parent,J.site,LevelRecipe.column s L 4,LevelRecipe.column s L 5⟩,
    L.lanes,q 5,q 6,q 1,q 7,LevelRecipe.demandStart s L,LevelRecipe.termStart s L⟩

end CompressorRecords.PortRefresh.OperandInputs

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshTraversalHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Refresh operands at a completed DFS node

The persistent state names the input level header. Public operands zero, one and two
name the owner site, popped parent node, and current level header. The sole child is
read through the parent row pointer. The parent node uses the canonical inverse-slot
and width columns named by the current header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TraversalHeaders

open BurstRAM PhaseRecipe Compression Compression.Refresh Compression.DegreeRefresh NewSlots
open OperandInputs RefreshMapOperands PairSimulation PairSimulation.NodeArguments DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

variable (s : LevelRecipe.Shape) {g : ℕ} (X : State s.a (s.a + g))
  (p : (X.Base × BitWord g) × Fin (2 ^ s.a)) (P : SlotGraph (Fin (2 ^ s.a)) s.dH)
  (hD : 1 < 2 ^ s.a) (hd : s.dH + 1 ≤ 2 ^ s.a₀)
  (internal : X.Base × BitWord g → Fin (2 ^ s.a) × Fin s.dH → ℕ)
  (A : Arena) (T U : IncidenceDirectory w) (C : LevelRecipe.Context w)

theorem HeadBank.keep {L : Layout} {i rows : ℕ} {m m' : Memory w} (data : HeadBank L i rows m)
    (same : ∀ n < levelHeaderWords L, m' (levelStart L i + n) = m (levelStart L i + n)) :
    HeadBank L i rows m' := by
  constructor
  · intro c
    rw [incidenceHead, Nat.add_assoc, same _ (by unfold levelHeaderWords; have := c.isLt; omega),
      ← Nat.add_assoc]
    exact data.incidence c
  · intro c
    change m' (levelStart L i + L.shape.scalarFields + 6 + c.val) = _
    rw [Nat.add_assoc, Nat.add_assoc, same _ (by unfold levelHeaderWords; have := c.isLt; omega)]
    simpa only [tableHead, Nat.add_assoc] using data.tables c

end CompressorRecords.PortRefresh.TraversalHeaders

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineBranchCut
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native branch cuts of the fixed online descriptor table

The data bursts of a term row occur between three empty entering control
calls and one empty returning call. Every valid source tape selects a term,
and all terms use the same number of motifs. These facts distinguish the
terms even in the presence of arbitrary later native calls. The ordinary
descriptor rows are executed from the memory produced by each preceding row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online.Run

open BurstRAM BranchSegments

variable {w d initial phases : ℕ} {C : Catalog d} (plan : Config C initial phases) (ports : Ports w)
local notation "q" => initial + phases

variable {cap : ℕ} {m : Memory w} {state : Word w}

/-- A finite interval of valid native rows, ending at a calendar boundary.
The ending ordinal may still have further phases to execute. -/
def Interval (cap : ℕ) : Memory w → List (Step d q w) → Prop
  | _, [] => True
  | m, s :: rest => s.Valid plan ports cap m ∧ Interval cap (post C q ports s.row) rest

/-- Concatenate the choice tapes of the successive rows in an online interval. -/
def intervalBits (steps : List (Step d q w)) := steps.flatMap fun s => rowChoices s.row

/-- Replay the interval's row reports in chronological order using the memory produced by each
preceding row. -/
def intervalLog : Memory w → List (Step d q w) → List (Report w)
  | _, [] => []
  | m, s :: rest => rowLog plan ports m s.phase s.row ++ intervalLog (post C q ports s.row) rest

end CompressorRecords.Schedule.Online.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScriptSnapshot
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The operands loaded by each actual compressor-script visit

The calendar and recipe compute an address and all public worker operands in
the current memory. The launcher copies these operands to the active frame,
increments the ordinal and preserves the row count. All addresses are derived
from the declared workspace layout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner.Script

open BurstRAM DescriptorSpace Schedule
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "g₀" => arity A.catalog
local notation "P₀" => Workspace.ports g₀ base

/-- Compute the level header used by the script recipe from the calendar and the current
memory. -/
def recipeState (m : Memory w) := LevelCalendar.header (Online.calendar A.plan) (P₀).data m

/-- Evaluate a recipe expression at a script occurrence using its level header and calendar
memory. -/
def operand (m : Memory w) (j : Fin A.size) (x : PhaseRecipe.Expr) : Word w :=
  x.eval (P₀).data (recipeState A base m) (Online.calendarMemory (d := A.size) P₀ m j)

end CompressorRecords.BlockPlanner.Script

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifting a physical source scan into the online block program

A visit identifies an occurrence of an actual finite worker, its operand
bank, initial and final cursors, and the complete branch tape. The launch
certificate reads those operands from the online recipe. The source trace
then replays on the prepared RAM. The scheduler's ordinal advances once
and the shared data for the next worker agrees with the raw source memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM Schedule BlockPlanner SourceTransport DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

namespace Visit

variable {A : Script} (v : Visit A w)

/-- The live memory values after the calendar, recipe and launcher calls. -/
structure Launch (ports : Ports w) (m : Memory w) : Prop where
  tag : (Online.rowInput A.plan ports m v.phase) ports.tag.val = 0
  ordinal : (Online.rowInput A.plan ports m v.phase) ports.ordinal.val = m ports.ordinal.val
  rows : (Online.rowInput A.plan ports m v.phase) ports.rows.val = m ports.rows.val
  start : Directory.start A.catalog ports (Online.rowInput A.plan ports m v.phase) = v.start
  stop : Directory.bound A.catalog ports (Online.rowInput A.plan ports m v.phase) = v.stop
  params : Directory.words A.catalog ports v.phase (Online.rowInput A.plan ports m v.phase) = v.params
  ready : Ready A.catalog v.phase ports v.params v.stop
    (Directory.prepared A.catalog ports (Online.rowInput A.plan ports m v.phase))
  nextOrdinal : ((Directory.prepared A.catalog ports (Online.rowInput A.plan ports m v.phase)) ports.ordinal.val).val =
    (m ports.ordinal.val).val + 1
  sameRows : (Directory.prepared A.catalog ports (Online.rowInput A.plan ports m v.phase)) ports.rows.val =
    m ports.rows.val

end Visit

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceSequence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing a complete chronological sequence of native descriptor visits

The input is the sequence of original source packets and its memory
invariants. Each row recipe is evaluated at its own calendar ordinal in
any live memory that agrees with that packet's input data. The construction
threads the *actual* post-memory of the dispatcher through all packets,
preserving source reports and branch choices, and terminates at exhaustion.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM BlockPlanner DescriptorSpace Schedule SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0
local notation "D" => Online.N A.size A.size
local notation "strideCell" => Fin.val (Schedule.Ports.directory pt - 1)
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex A.size A.size)
local notation "Pkt" => SourceWalk.Packet (Visit A w) w

/-- Facts obtained by inspecting the actual source program for this packet. -/
structure Checked (cap : ℕ) (p : Pkt) : Prop where
  positiveFuel : 0 < p.stage.fuel
  recipeClock : (A.plan.recipes p.stage.phase).2.code.length+1+2*D+5 ≤ cap
  dataClock : p.stage.fuel+3+4*((A.catalog p.stage.phase).params+1)+2*D+5 ≤ cap
  progress : Progress p.stage.stop p.stage.start p.reports
  read : Reads (H ≤ ·) (eventLog p.reports)
  write : Writes (H ≤ ·) (eventLog p.reports)

/-- Physical recipe evaluation at the packet's true offset. -/
def Prepared (ordinal total : ℕ) (p : Pkt) : Prop :=
  ∀ m : Memory w, Agree (H ≤ ·) p.input m → (m (pt).ordinal.val).val = ordinal →
    (m (pt).rows.val).val = total → m (pt).tag.val = tag → m strideCell = (levelWords L : Word w) →
    (Online.calendar A.plan).phase ordinal = p.stage.phase.val ∧ p.stage.Launch pt m


end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native header packets at their actual script occurrences -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.HeaderPacket

open BurstRAM PhaseRecipe BlockPlanner BlockHeaderRun DescriptorSpace SourceTransport SourceOnline
open scoped Fin.CommRing

variable {w : ℕ}

/-- A worker executes the evaluated public operands and stops at the planner's
exclusive cursor bound. Its actual reads and writes stay in descriptor data. -/
structure Run (L : Layout) (pub : Fin 5 → Word w) (s : Word w) (v : BlockPlanner.Visit)
    (m : Memory w) (rs : List (Report w)) (fuel : ℕ) (bits : List (List Bool)) : Prop where
  positive : 0 < fuel
  execute : let M := (v.worker.table.instantiate w (fun i ↦ (v.params i).eval pub s m)).program
    runSegment M fuel (some (v.initial.eval pub s m)) m bits = some rs
  progress : Progress (v.stop.eval pub s m) (v.initial.eval pub s m) rs
  read : Reads (levelStart L 0 ≤ ·) (eventLog rs)
  write : Writes (levelStart L 0 ≤ ·) (eventLog rs)

/-- The phase index is an actual occurrence in the catalog, including when
several occurrences share the same native code. -/
def attach (A : Script) (j : Fin A.size) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (fuel : ℕ) (bits : List (List Bool)) : SourceOnline.Visit A w :=
  ⟨j,fuel,(A.visit j).initial.eval pub s m,(A.visit j).stop.eval pub s m,
    fun i ↦ ((A.visit j).params i).eval pub s m,bits⟩

open Compression LevelFields

end CompressorRecords.HeaderPacket

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading local worker operands in a whole-level scan

For each parameter and for the local cursor, the prologue computes
`base + globalRow * stride`, optionally reads the word there, and adds a
fixed offset. The source-worker registers remain zero until its body starts.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlatRows

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

open _root_.OAI.Computability.VPVNP.CompressorRecords.Frame (update_left)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Frame (update_right)
open _root_.OAI.Computability.VPVNP.LiveStageLink (probe_append)
open _root_.OAI.Computability.VPVNP.LiveStageLink (bits_append)

variable {w r k : ℕ}

variable (load : Fin (k+1) → Bool) (p : Public k w) (s : Word w) (m : Memory w)

/-- Complete prologue event list for a global row, including the operand reads and cursor
arithmetic. -/
def events := [.tick] ++ (List.finRange (k+1)).flatMap (operandEvents load p s m) ++ [.tick,.tick]

end CompressorRecords.FlatRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowWorker
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed whole-level worker for repeated local descriptor calls

The original worker runs with the computed public operands and local cursor.
A successful return advances the global row cursor, while choice streams,
external effects and rejection agree with the original body.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlatRows

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open _root_.OAI.Computability.VPVNP.PrimedStackRAM (contains_indexed)

variable {w p r k : ℕ} (T : Template p r k) (load : Fin (k+1) → Bool)

def liftConfig (global : Word w) (operands : Fin k → Word w) (c : Config w p r) :
    Config w (PCs p r load) (Registers r k) :=
  ⟨bodyPC load c.pc,global,registers c.reg (Fin.snoc operands c.persistent) ![global,1,global+1],c.privateMem⟩

/-- Preserve the body's events and rejection, and replace a successful return by the next
global row cursor. -/
def result (s : Word w) (rep : Report w) : Report w := ⟨rep.events,rep.result.map (fun _ => s+1)⟩

end CompressorRecords.FlatRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleKeyTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing keys for every thick-wire and motif bundle

The preimage table has two consecutive sets of bundle rows. Each set has
a fixed number of live entries per row. The key table uses the same stride
as the ID table, so the rank scan reads its row and offset directly.
Successive runs of the three-probe worker share their external memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleKeys

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression

variable {w : ℕ}

namespace KeyTable

variable (t : KeyTable w)

/-- Instantiate the row counts for the dyadic packing with `n` base sites,
degree `2^a`, and `g` residual lane bits. -/
def dyadic (ids keys output widths : Word w) (stride n a g : ℕ) : KeyTable w where
  idsBase := ids
  keyBase := keys
  outputBase := output
  widthBase := widths
  bundles := numBundles n a g
  stride := stride
  thickCount := 2 ^ Shrink.colors a * 2 ^ a / 4
  motifCount := PackingData.pieceCount (2 ^ a) (Shrink.colors a)
  arcCount := (n * 2 ^ packingLaneBits a g) * 2 ^ a

end KeyTable

end CompressorRecords.BundleKeys

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleFixedGatherScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A complete fixed-program scan of the two bundle key tables

A cursor visits the live positions of the uniform-stride rectangle. At each
position the program reads the stored arc ID, follows it to the original key,
and writes the key at the same physical slot in the output. The slot embedding
determines every live address and lets the frame include all padding.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w N S A : ℕ}

/-- The same public bank and program execute every visit. All live slots
contain the corresponding original classifier key. Every other cell,
including a padding slot in the output rectangle, retains its value. -/
structure FullRun (p : Fin 7 → Word w) (initial : Memory w) (slot : Fin N ↪ Fin S)
    (rs : List (Report w)) : Prop where
  executed : runSegment ((template visit 0).instantiate w p).program 29 (some 0)
    initial (List.replicate N []) = some rs
  cursor : endState (some 0) rs = some (word N)
  readback : ∀ j : Fin N, after initial (eventLog rs) ((p 6).val + (slot j).val) =
    initial ((p 5).val + (initial ((p 4).val + (slot j).val)).val)
  frame : ∀ a, (∀ j : Fin N, a ≠ (p 6).val + (slot j).val) → after initial (eventLog rs) a = initial a
  length : rs.length = N
  work : ∀ r ∈ rs, r.events.length = 28 ∧ r.probes = 3
  cost : RAMBuckets.cost Report.probes rs = 4*N

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPortRankRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-degree rank worker indexed by the old outgoing port

The burst call loads the port's classified owner, its key, and its owner's
count. It scans a fixed number of cells in the owner's key row. A saturating
countdown masks the unused tail of a thick row, so the initial contents of the
tail cells are immaterial. The resulting rank is written at the old port's
absolute address, and the returned cursor advances to the next port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRankRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Sample `cap` consecutive key words beginning at the old port owner's row, including any
unused tail cells. -/
def row (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (cap : ℕ) :=
  samples m (start p m i) cap

/-- Rank of the old port's key as a machine word. Count strictly smaller keys in the sampled
row prefix limited by the owner's stored count. -/
def result (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (cap : ℕ) : Word w :=
  Fin.ofNat _ (((row p m i cap).take (lengthAt p m i).val).countP fun x ↦ decide (x < pivot p m i))

end CompressorRecords.PortRankRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleRankedTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ranking all old ports from the completed bundle lists

The native gather schedule runs on the append pass's memory. The rank
scan starts in the resulting memory, uses the same owner and count cells,
and writes the sorted bundle number for every original arc. No input about
the contents of the unused tail of a thick-wire row is required.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData
open BundleLists BundleRank BundleKeys PortRankRAM

variable {V H Tag L : Type} {n d c A w N J : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)
variable (p : Fin 6 → Word w) (keys out widths dest : Word w)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Readback of both classes from the one rank column indexed by the original ports. -/
structure Ranked (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (hc : 2 ≤ c)
    (dest : Word w) (m : Memory w) : Prop where
  motif : ∀ b (x : P.MotifFiber b), m (dest.val+(arcs x.val.val).val) =
    Fin.ofNat _ (P.sortedBundleNumbering vertices tags hc b x).val
  thick : ∀ b (x : P.ThickFiber b), m (dest.val+(arcs x.val.val).val) =
    Fin.ofNat _ (P.sortedThickNumbering hc b x).val

end CompressorRecords.BundleGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleWidthScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sorting the old widths by absolute bundle and rank

One burst call per old outgoing port reads its bucket, its rank, and its width.
It copies the width directly into that rank of the corresponding bundle row.
Each row is visited in old-port scan order but is stored in sorted key order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleWidthScatter

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData BundleLists

variable {w : ℕ}

/-- Address of the width's destination, determined by the port's bucket, the public row stride,
and its rank. -/
def outAddress (p : Fin 5 → Word w) (m : Memory w) (i : Word w) : Word w :=
  p 4 + m (source p 0 i).val * p 3 + m (source p 1 i).val

/-- Read the width of the current old port from the third input column. -/
def width (p : Fin 5 → Word w) (m : Memory w) (i : Word w) : Word w := m (source p 2 i).val

/-- The ticks, three input reads, and single width write made by one scatter visit. -/
def events (p : Fin 5 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  let read (t : Fin 3) := Event.read (source p t i) (m (source p t i).val)
  [.tick,.tick,.tick,read 0,.tick,.tick,read 1,.tick,.tick,read 2,
   .tick,.tick,.tick,.tick,.tick,.write (outAddress p m i) (width p m i),.tick,.tick]

/-- Exactly the occupied width cells of the scanned prefix have been written. -/
structure Filled (p : Fin 5 → Word w) (initial m : Memory w) (k : ℕ)
    (payload : Word w → Word w → Word w := fun _ x ↦ x) : Prop where
  readback : ∀ j < k, m (outAddress p initial (word j)).val = payload (word j) (width p initial (word j))
  frame : ∀ a, (∀ j < k, a ≠ (outAddress p initial (word j)).val) → m a = initial a

/-- The input cells are disjoint from all scatter destinations, and distinct live ports have
distinct destinations. -/
structure Regions (p : Fin 5 → Word w) (initial : Memory w) (A : ℕ) : Prop where
  apart : ∀ t j, j < A → ∀ l < A, (source p t (word j)).val ≠ (outAddress p initial (word l)).val
  unique : ∀ j < A, ∀ l < A, outAddress p initial (word j) = outAddress p initial (word l) → j = l

variable {V H Tag L : Type} {d c n A : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (dd : P.ThickNumbering)

variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

/-- First width word of a chosen absolute bundle. -/
def rowBase (p : Fin 5 → Word w) (site : Site V Tag L ≃ Fin n) (b : Bucket V Tag L d) : Word w :=
  p 4 + word (bucketIndex site b).val * p 3

end CompressorRecords.BundleWidthScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundlePrefixRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native prefix sums of sorted thick-wire widths

A persistent cursor visits each live width in row order. On the first visit
to a bundle the running total is reset, regardless of the previous memory
contents. The start of each wire and the final total of each bundle are
written to separate descriptor tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundlePrefixRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- Execution and work of a prefix of the native calls. -/
structure ScanRun (p : Fin 5 → Word w) (B t : ℕ) (initial : Memory w) (rs : List (Report w)) : Prop where
  executed : runSegment ((template visit 0).instantiate w p).program 25 (some 0)
    initial (List.replicate t []) = some rs
  cursor : endState (some 0) rs = some (Fin.ofNat _ t)
  saved : Saved p B t initial (after initial (eventLog rs))
  length : rs.length = t
  work : ∀ r ∈ rs, r.probes = 4 ∧ r.events.length = 24
  cost : RAMBuckets.cost Report.probes rs = 5 * t

/-- Full row-major execution, including exact natural wire offsets and row
totals. The frame includes the padding cells between live row prefixes. -/
structure FullRun (p : Fin 5 → Word w) (B : ℕ) (initial : Memory w) (rs : List (Report w)) : Prop
    extends ScanRun p B (B * (p 0).val) initial rs where
  starts : ∀ b < B, ∀ j < (p 0).val, (after initial (eventLog rs) ((p 3).val + b * (p 1).val + j)).val =
    prefixSum p initial b j
  totals : ∀ b < B, (after initial (eventLog rs) ((p 4).val + b)).val = prefixSum p initial b (p 0).val
  frame : ∀ addr,
    (∀ b < B, ∀ j < (p 0).val, addr ≠ (p 3).val + b * (p 1).val + j) →
    (∀ b < B, addr ≠ (p 4).val + b) → after initial (eventLog rs) addr = initial addr

end CompressorRecords.BundlePrefixRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundlePrefixGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field starts and totals in the two sorted rows of a packed bundle

Each prefix scan reads a fixed-size live row within a rectangle. The thick row
uses the old concatenation order, and the motif row uses the CD piece numbers.
Their two full scans run consecutively on the external width arrays produced by
scattering the original ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundlePrefixGraph

open BurstRAM Compression Compression.PackingData BundleLists BundlePrefixRAM

variable {w : ℕ}

variable {V H Tag L : Type} {d c n A : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (site : Site V Tag L ≃ Fin n)
variable (old : Arc V H Tag L d c → ℕ)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L] [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- The AB width producer reads one old thick-wire total per absolute bundle. -/
def ThickTotals (totalBase : Word w) (post : Memory w) : Prop :=
  ∀ b, (post (totalBase.val+(portIndex site b).val)).val = P.bundleWidth old b

/-- Sum of the original CD widths assigned to a bundle. -/
def motifTotal (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d) : ℕ := ∑ x : P.MotifFiber b, old x.1.1

variable (dd : P.ThickNumbering) (cd : P.BundleNumbering)

/-- The original arc width carried by a thick wire in the selected bundle. -/
abbrev thickWidth (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d) (x : P.ThickFiber b) := old x.1.1
/-- The original arc width carried by a CD motif assigned to the selected bundle. -/
abbrev motifWidth (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d) (x : P.MotifFiber b) := old x.1.1

/-- The two prefix workers, and the typed contents of all six tables after the
second worker finishes. Each worker's full frame is available in its report. -/
structure Completed (t u : Fin 5 → Word w) (initial : Memory w) (ts us : List (Report w)) : Prop where
  thick : FullRun t (n*d) initial ts
  motif : FullRun u (n*d) (after initial (eventLog ts)) us
  thickWidths : Widths (portIndex site) dd (thickWidth P old) t (after (after initial (eventLog ts)) (eventLog us))
  motifWidths : Widths (portIndex site) cd (motifWidth P old) u (after (after initial (eventLog ts)) (eventLog us))
  thickStarts : Starts (portIndex site) dd (thickWidth P old) t (after (after initial (eventLog ts)) (eventLog us))
  motifStarts : Starts (portIndex site) cd (motifWidth P old) u (after (after initial (eventLog ts)) (eventLog us))
  thickTotals : ThickTotals P site old (t 4) (after (after initial (eventLog ts)) (eventLog us))
  motifTotals : ∀ b, ((after (after initial (eventLog ts)) (eventLog us)) ((u 4).val+(portIndex site b).val)).val =
    motifTotal P old b

end CompressorRecords.BundlePrefixGraph

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous demand and thick-wire width columns

After the sorted-width scatter and the two old-field prefix scans, one native
balanced-piece scan materializes all AB widths. It preserves the sorted CD
widths, the original thick-wire widths, and the starts of both old field
families. Thus the AB and CD words for a single term share a bundle and rank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandWidths

open Compression Compression.PackingData BurstRAM PrimedStackRAM BundleLists
open BundlePrefixGraph (Widths Starts thickWidth motifWidth)

variable {w B : ℕ}

variable {V H T L : Type} {d c n : ℕ} [AddCommGroup H] [AddCommGroup T] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype T] [Fintype L]
variable [DecidableEq V] [DecidableEq T] [DecidableEq L]
variable (P : PackingData V H T L d c) (site : Site V T L ≃ Fin n) (old : Arc V H T L d c → ℕ)
variable (dd : P.ThickNumbering) (cd : P.BundleNumbering)

/-- All demand widths and all old and AB field offsets in one memory snapshot. -/
structure Stored (thick cdRows ab : Fin 5 → Word w) (mem : Memory w) : Prop where
  thickWidths : Widths (portIndex site) dd (thickWidth P old) thick mem
  cdWidths : Widths (portIndex site) cd (motifWidth P old) cdRows mem
  thickStarts : Starts (portIndex site) dd (thickWidth P old) thick mem
  cdStarts : Starts (portIndex site) cd (motifWidth P old) cdRows mem
  ab : ABWidths.ABColumns P cd site old ab mem

end CompressorRecords.DemandWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkKernelSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical slice records of the six-party shrinking kernel

AB reads use the two bundle numberings at both endpoints. Surviving wires
use the selected payload-plus-selector width and the fixed subdivision count
of their role edge. The live frame stores the source offset, target offset
and length used by the local kernel.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceArrays

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData
open SliceSchedule

variable {w : ℕ}

/-- The target width, copied length and offsets left by the descriptor builder
are the word sections consumed by the source and target role maps. -/
theorem surviving_frame (b q : ℕ) (hq : 0 < q) {B : Word w} {prior mem : Memory w}
    (stored : Stored B [b] (List.ofFn (splitWidth b q)) prior mem) (j : Fin q) :
    let frame := frameHead B.val 1 q + 3*j.val
    (mem (frame+2)).val = splitWidth b q j ∧
    ∀ k : Fin (splitWidth b q j), (mem (frame+1)).val = 0 ∧
      (mem frame).val+k.val = (ShrinkPayload.sliceBits b q hq ⟨j,k⟩).val := by
  intro frame
  let ws := List.ofFn (splitWidth b q)
  have hj : j.val < [b].length*ws.length := by simp [ws]
  have eqn := surviving_sliceAt b q hq j
  have hlen := stored.lengths j.val hj
  rw [eqn] at hlen
  refine ⟨by simpa only [List.length_singleton,List.length_ofFn,frame] using hlen,?_⟩
  intro k
  have hp : 0 < (sliceAt [b] ws j.val).length := by rw [eqn]; exact Nat.zero_lt_of_lt k.isLt
  obtain ⟨h₁,h₂⟩ := stored.offsets j.val hj hp
  rw [eqn] at h₁ h₂
  simp only [List.length_singleton,List.length_ofFn] at h₁ h₂
  refine ⟨h₂,?_⟩
  rw [show (mem frame).val = (ws.take j.val).sum from h₁,ShrinkPayload.sliceBits_offset]
  simp [ws,← Fin.ofFn_take_eq_take_ofFn j.isLt.le,List.sum_ofFn,Fin.take]

end CompressorRecords.ShrinkSliceArrays

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Indexed memory and complete greedy scans

The mutable assignments occupy one word per base vertex. Each fixed-stride
record following those cells contains the assignment's address, the address
of the next record, and the operand pointers read by the native visit. This
layout permits the same fixed instruction table to visit the entire base.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM Compression Compression.SlotGraph

variable {w N width : ℕ} {V A : Type*}

namespace WalkLayout

variable (L : WalkLayout w N width)

/-- The machine's complete native execution, final cursor, labels, and exact per-call cost. -/
def Pass (m : Memory w) (arity n : ℕ) (encode : A → Word w) (order : V ≃ Fin N)
    (f : V → A) : Prop :=
  ∃ reports, runSegment (visitMachine w arity n).program (1 + (visitCode arity n).length)
      (some (L.base 0)) m (List.replicate N []) = some reports ∧
    endState (some (L.base 0)) reports = some (L.base N) ∧
    L.Represents m (after m (eventLog reports)) encode order f ∧ reports.length = N ∧
    ∀ r ∈ reports, r.events.length = 12 + ((4 * arity + 4) * n + 4) * n ∧
      countProbes r.events = 3 + 2 * arity * n * n

end WalkLayout
end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedyLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fresh storage for the shrinking step's color and tag assignments

Both directed mate arrays and the original lane displacement stay in the
input incidence directory. New storage contains the two complete assignment
directories, one projected tag per outgoing base port, and a shared zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy

variable {w a l : ℕ}

theorem OldBelow.cell {X : State a l} {T : IncidenceDirectory w} {origin : ℕ}
    (h : OldBelow X T origin) (c : Fin 6) (j : Word w)
    (hj : j.val < Fintype.card X.Base * 2 ^ l * 2 ^ a) : (T.column c + j).val < origin := by
  rw [Fin.val_add]
  exact (Nat.mod_le _ _).trans_lt (Nat.add_lt_add_left hj _ |>.trans_le (h c))

theorem OldBelow.fit {X : State a l} {T : IncidenceDirectory w} {origin : ℕ} (old : OldBelow X T origin) :
    Fintype.card X.Base * 2 ^ l * 2 ^ a ≤ origin := by have := old 0; omega


theorem OldBelow.baseFits {X : State a l} {T : IncidenceDirectory w} {origin : ℕ}
    (old : OldBelow X T origin) : Fintype.card X.Base * 2 ^ a ≤ origin :=
  (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l))).trans old.fit

theorem OldBelow.laneFits {X : State a l} {T : IncidenceDirectory w} {origin : ℕ}
    (old : OldBelow X T origin) (room : origin < 2 ^ w) : l ≤ w := by
  have npos : 0 < Fintype.card X.Base := Fintype.card_pos
  have h : 2 ^ l ≤ origin :=
    (Nat.le_mul_of_pos_left _ npos).trans ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans old.fit)
  exact Nat.le_of_not_gt fun bad => (Nat.pow_lt_pow_right (by decide : 1 < 2) bad).not_ge (h.trans room.le)

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkTagColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting the shrinking tag increments from the displacement column

Before the greedy tag scan, each base port contributes the tag component of its
old displacement. The worker skips the residual lane bits by division, takes
the low tag bits, and writes a separate column in base-port order. A final call
initializes the zero operand used for absent increments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTagColumn

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression
open scoped Fin.CommRing

variable {w a g : ℕ}

/-- The shift columns do not overlap. The final zero cell is distinct from
all populated output rows. -/
structure Regions (p : Fin 5 → Word w) (B : ℕ) : Prop where
  fits : B ≤ 2^w
  source : ∀ i j : ℕ, i < B → j < B → cell (p 0) i ≠ cell (p 1) j
  zero : ∀ i : ℕ, i < B → cell (p 1) i ≠ (p 2).val

section Dispatcher

open OrdinalRun Schedule SourceTransport

/-- The actual word addresses used by an indexed column, including wrapping heads. -/
def InColumn (base : Word w) (B x : ℕ) : Prop := ∃ i < B, x = cell base i

end Dispatcher

end CompressorRecords.ShrinkTagColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyLevelPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Planning the ordered greedy scans for a shrinking level

The initializer receives the current level's base mate pointers in its public
frame. The color and tag labels occupy separate arenas, each immediately
followed by its fixed-stride records. A read starts at the first record and
stops at the address just past the last record.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyLevelPlan

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe BlockPlanner Greedy
open scoped Fin.CommRing

variable {w : ℕ} {pub : Fin 5 → Word w} {state : Word w} {m : Memory w}
variable {shape : DescriptorSpace.Shape} {step a n g start : ℕ} {origin : Expr} {T : IncidenceDirectory w}

/-- Values supplied by the physical level header and the chosen scratch origin. -/
structure Reads (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr)
    (pub : Fin 5 → Word w) (state : Word w) (m : Memory w) (n g start : ℕ) (T : IncidenceDirectory w) : Prop where
  vertices : (LevelFields.vertices step).eval pub state m = (n : Word w)
  degree : (LevelFields.degree step).eval pub state m = ((2 ^ a : ℕ) : Word w)
  residual : (LevelFields.residualLanes step).eval pub state m = ((2 ^ g : ℕ) : Word w)
  incidence : ∀ c, (LevelFields.incidence shape step c).eval pub state m = T.column c
  origin : origin.eval pub state m = (start : Word w)

variable (h : Reads shape step a origin pub state m n g start T)

include h

theorem eval_firstRecord (labels : Expr) (z : ℕ) (hl : labels.eval pub state m = (z : Word w)) :
    (firstRecord step labels).eval pub state m = ((z + n : ℕ) : Word w) := by
  change labels.eval pub state m + (LevelFields.vertices step).eval pub state m = _
  rw [hl, h.vertices, Nat.cast_add]

theorem eval_recordsEnd (labels : Expr) (width z : ℕ) (hl : labels.eval pub state m = (z : Word w)) :
    (recordsEnd step width labels).eval pub state m = ((z + n + n * (2 + width) : ℕ) : Word w) := by
  change (firstRecord step labels).eval pub state m + (LevelFields.vertices step).eval pub state m *
    ((2 + width : ℕ) : Word w) = _
  simp only [eval_firstRecord h _ _ hl, h.vertices, Nat.cast_add, Nat.cast_mul]

theorem eval_offsetBase : (offsetBase step a origin).eval pub state m = (GreedyArena.offsetBase start n a : Word w) :=
  eval_recordsEnd h _ _ _ h.origin

theorem eval_shiftBase : (shiftBase step a origin).eval pub state m = (GreedyArena.shiftBase start n a : Word w) :=
  eval_recordsEnd h _ _ _ (eval_offsetBase h)

theorem eval_zeroAddress : (zeroAddress step a origin).eval pub state m = (GreedyArena.zeroCell start n a : Word w) := by
  change (shiftBase step a origin).eval pub state m +
    (LevelFields.vertices step).eval pub state m * (LevelFields.degree step).eval pub state m = _
  rw [eval_shiftBase h, h.vertices, h.degree, GreedyArena.zeroCell, Nat.cast_add, Nat.cast_mul]

theorem eval_greedyStop : (greedyStop step a origin).eval pub state m = (GreedyArena.greedyStop start n a : Word w) := by
  change (zeroAddress step a origin).eval pub state m + (1 : ℕ) = _
  rw [eval_zeroAddress h, GreedyArena.greedyStop, Nat.cast_add]

end CompressorRecords.GreedyLevelPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedyPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # External state transfer between the shrinking assignment passes -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy

variable {w N width d : ℕ} {V A : Type*}

namespace Assignment

variable {L : WalkLayout w N width} {T : PortTables w} {G : SlotGraph V d} {order : V ≃ Fin N}
    {rows : OperandRows d} {arity n : ℕ} {m : Memory w} {encode : A → Word w} {label : V → A}
    (P : Assignment L T G order rows arity n m encode label)

theorem atLabel (v : V) : P.post (L.label (order v)).val = encode (label v) := P.readMemory.labels v

theorem frame (z : ℕ) (away : z < L.origin ∨ L.limit ≤ z) : P.post z = m z := by
  have h := P.readMemory.frame z (away.imp_right (fun h => by unfold WalkLayout.limit at h; omega))
  change P.post z = _ at h
  rw [h, P.prepMemory]
  rcases away with hz | hz
  · simp [WalkLayout.initialMemory, hz]
  · exact L.initialMemory_after _ _ hz

end Assignment

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing the shrinking placement directory from the old incidence table

The tag extraction visits the old outgoing slots and initializes the zero
operand. A color scan and an offset scan then fill their disjoint fresh
directories. The full old displacement word remains available to the
placement worker, while the offset worker sees only the projected tag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy
open scoped Fin.CommRing

variable {w a g : ℕ}

theorem destCell (origin n a w i : ℕ) (room : greedyStop origin n a < 2 ^ w) (hi : i < n * 2 ^ a) :
    ShrinkTagColumn.cell (CursorRAM.encode w (shiftBase origin n a)) i = shiftBase origin n a + i := by
  have hstop : shiftBase origin n a + n * 2 ^ a + 1 < 2 ^ w := room
  change ((Fin.ofNat (2 ^ w) (shiftBase origin n a)) + (i : Word w)).val = _
  rw [Fin.val_add, Fin.val_natCast, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : shiftBase origin n a < 2 ^ w), Nat.mod_eq_of_lt (by omega)]

theorem projection_frame (X : ShrinkingState a g) (T : IncidenceDirectory w) (origin : ℕ) (m : Memory w)
    (room : greedyStop origin (Fintype.card X.Base) a < 2 ^ w)
    (r : ShrinkTagColumn.Result (projectionWords T origin (Fintype.card X.Base) a g) (Fintype.card X.Base * 2 ^ a) m)
    (z : ℕ) (hz : z < shiftBase origin (Fintype.card X.Base) a) :
    projectedMemory X T origin m z = m z := by
  let n := Fintype.card X.Base
  change greedyStop origin n a < 2 ^ w at room
  have hs : zeroCell origin n a < 2 ^ w := Nat.lt_of_succ_lt room
  change z < shiftBase origin n a at hz
  apply r.preserve z
  · change z ≠ (zeroCell origin n a) % (2 ^ w)
    rw [Nat.mod_eq_of_lt hs]; change z ≠ shiftBase origin n a + n * 2 ^ a
    omega
  · intro i hi
    rw [show (projectionWords T origin n a g) 1 = CursorRAM.encode w (shiftBase origin n a) by rfl,
      destCell origin n a w i room hi]
    omega

theorem region (X : ShrinkingState a g) (T : IncidenceDirectory w) (origin : ℕ)
    (old : OldBelow X T origin) (room : greedyStop origin (Fintype.card X.Base) a < 2 ^ w) :
    ShrinkTagColumn.Regions (projectionWords T origin (Fintype.card X.Base) a g) (Fintype.card X.Base * 2 ^ a) := by
  let n := Fintype.card X.Base
  have hb := bounds origin n a
  change origin + n ≤ _ ∧ _ at hb
  have fit := old.baseFits
  change greedyStop origin n a < 2 ^ w at room
  have hs : zeroCell origin n a < 2 ^ w := Nat.lt_of_succ_lt room
  change n * 2 ^ a ≤ origin at fit
  refine ⟨fit.trans (by omega), ?_, ?_⟩
  · intro i j hi hj
    change i < n * 2 ^ a at hi
    change j < n * 2 ^ a at hj
    change (T.shift + (i : Word w)).val ≠ ShrinkTagColumn.cell (CursorRAM.encode w (shiftBase origin n a)) j
    have he : (T.shift + (i : Word w)).val < origin := old.cell 2 _ ((Nat.mod_le i _).trans_lt
      (hi.trans_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))))
    rw [destCell origin n a w j room hj]; omega
  · intro i hi
    change i < n * 2 ^ a at hi
    change ShrinkTagColumn.cell (CursorRAM.encode w (shiftBase origin n a)) i ≠ zeroCell origin n a % (2 ^ w)
    rw [destCell origin n a w i room hi, Nat.mod_eq_of_lt hs]
    change shiftBase origin n a + i ≠ shiftBase origin n a + n * 2 ^ a
    omega

namespace Run

variable {X : ShrinkingState a g} {T : IncidenceDirectory w} {origin : ℕ} {m : Memory w}
variable (r : Run X T origin m)

/-- The final memory of the greedy shrinking run, after the offset assignment completes. -/
def post : Memory w := r.offsets.post

theorem below (z : ℕ) (hz : z < origin) : r.post z = m z := by
  let n := Fintype.card X.Base
  have hb := bounds origin n a
  change origin + n ≤ _ ∧ _ at hb
  exact (r.offsets.frame z (.inl (by change z < offsetBase origin n a; omega))).trans
    ((r.color.frame z (.inl hz)).trans (projection_frame X T origin m r.room r.projection z (by change z < shiftBase origin n a; omega)))

theorem color_at (x : X.Base) :
    r.post (CursorRAM.encode w (colorBase origin) + CursorRAM.encode w (X.baseIndex x).val).val =
      CursorRAM.encode w ((orderedDyadicPacking X.slots X.baseIndex).color x).val := by
  let n := Fintype.card X.Base
  let L := colorLayout w origin n a r.room
  rw [show colorBase origin = L.origin by rfl, address_label]
  apply (r.offsets.frame _ (.inl ?_)).trans (r.color.atLabel x)
  have hx : (X.baseIndex x).val < n := (X.baseIndex x).isLt
  change (L.label (X.baseIndex x)).val < offsetBase origin n a
  rw [WalkLayout.label_val]
  have hb := (bounds origin n a).1
  change colorBase origin + (X.baseIndex x).val < offsetBase origin n a
  omega

theorem offset_at (x : X.Base) :
    r.post (CursorRAM.encode w (offsetBase origin (Fintype.card X.Base) a) + CursorRAM.encode w (X.baseIndex x).val).val =
      tagWord r.tagFit ((orderedDyadicPacking X.slots X.baseIndex).offset x) := by
  let L := tagLayout w origin (Fintype.card X.Base) a r.room
  rw [show offsetBase origin (Fintype.card X.Base) a = L.origin by rfl, address_label]
  exact r.offsets.atLabel x

end Run


namespace Run

variable {X : ShrinkingState a g} {T : IncidenceDirectory w} {origin : ℕ} {m : Memory w} (r : Run X T origin m)

/-- Chronological reports of the two tag-extraction visits, the color setup and
reader, and the tag setup and reader. -/
def reports : List (Report w) :=
  ShrinkTagColumn.reports (projectionWords T origin (Fintype.card X.Base) a g)
    (Fintype.card X.Base * 2 ^ a) m ++ r.color.prep ++ r.color.reads ++ r.offsets.prep ++ r.offsets.reads

end Run

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan classifying each old outgoing port

The old port's mate selects two of the six input addresses. During the scan
these addresses and their contents agree with their values in the initial
memory. Each old port receives a bucket and a sorting key in separate output
columns. A complete scan costs nine units per old port, including the call.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- The returned registers, external work and complete memory contents of a
bundle scan, including the untouched portion of each output column. -/
structure ScanResult (p : Fin 11 → Word w) (N k n : ℕ) (m : Memory w) (rs : List (Report w)) : Prop where
  endCursor : endState (some (Fin.ofNat _ k)) rs = some (Fin.ofNat _ (k+n))
  calls : rs.length = n
  work : ∀ r ∈ rs, r.events.length = visit.length ∧ countProbes r.events = 8
  cost : RAMBuckets.cost (fun r : Report w ↦ countProbes r.events) rs = 9*n
  readback : ∀ (t : Fin 2) (i : Word w), k ≤ i.val → i.val < k+n →
    after m (eventLog rs) (outAddr p t i) = field p m i t
  preserve : ∀ addr, (∀ (t : Fin 2) (i : Word w), k ≤ i.val → i.val < k+n → addr ≠ outAddr p t i) →
    after m (eventLog rs) addr = m addr
  inputs : ∀ (c : Fin 6) (i : Word w), i.val < N →
    after m (eventLog rs) (readAddress p m i c).val = m (readAddress p m i c).val

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Classification of all actual old arcs in a shrinking pass

The complete native scan assigns every absolute outgoing slot to its thick-wire
or CD bundle and writes its relative sorting key. Distinct parallel wires retain
their original array indices. The combined bucket column can serve immediately
as the owner array of the bounded-append pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open Compression BurstRAM PrimedStackRAM BundleKeys
open scoped Fin.CommRing

variable {V : Type} {n a g w : ℕ}
variable (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin n)
local notation "P" => orderedDyadicPacking G order
local notation "A" => n*2^(packingLaneBits a g)*2^a

/-- Test whether both endpoints of an old arc are thick under the shrinking placement, making
the arc a thick payload wire. -/
def bothThick (e : OldArc V a g) : Bool :=
  decide ((P).thick (sourcePosition e) ∧ (P).thick (sourcePosition ((P).actual e)))

/-- Numerical bucket and key columns indexed by the original absolute arc number. -/
structure Classified (p : Fin 11 → Word w) (m : Memory w) : Prop where
  owner : ∀ (i : Word w), i.val < A → m (p 9+i).val =
    BundleLists.wordOwner P (oldArcOrder order) (Shrink.packedIndex order) i
  key : ∀ e : OldArc V a g, (m (p 10 + Fin.ofNat _ (oldArcOrder order e).val).val).val =
    keyAt order (bothThick G order e) e

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRankedDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The first four native passes for a shrinking state

Starting with the incidence and placement directories, the four passes classify
the arcs, append their IDs, gather their sorting keys, and write their ranks.
The output rank and original width of every port are now both directly
addressed by its actual outgoing ID. Each pass starts in the post-memory of
the preceding one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData BundleKeys
open BundleGather BundleRank

variable {w a g : ℕ}
variable (X : State a (packingLaneBits a g))
local notation "N" => Fintype.card X.Base
local notation "A" => N * 2^(packingLaneBits a g) * 2^a
local notation "D" => (2:ℕ)^a
local notation "C" => Shrink.colors a
local notation "cap" => pieceCount D C
local notation "P" => X.packingData
local notation "arcs" => oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex

variable (T : IncidenceDirectory w) (p : Fin 11 → Word w) (q : Fin 6 → Word w)
variable (out dest : Word w)
local notation "K" => KeyTable.dyadic (q 5) (p 10) out T.width (Fin.val (q 4)) N a g
local notation "R" => rankPublic q (p 10) out dest

/-- Post-memory at each pass boundary is computed from the preceding reports. -/
structure RankedDirectoryRun (m : Memory w) (cs ls gs rs : List (Report w)) : Prop where
  classify : runSegment ((template visit 0).instantiate w p).program (1+visit.length)
    (some 0) m (List.replicate A []) = some cs
  append : runSegment ((template collectPreimage 3).instantiate w q).program 23 (some 0)
    (after m (eventLog cs)) (List.replicate A []) = some ls
  lists : PreimagesAt q (BundleLists.wordOwner P arcs sites) (after (after m (eventLog cs)) (eventLog ls)) A
  gather : runSegment ((template Fixed.visit 0).instantiate w (Fixed.parameters K)).program 29 (some 0)
    (after (after m (eventLog cs)) (eventLog ls)) (List.replicate A []) = some gs
  gatherCursor : endState (some 0) gs = some (Fin.ofNat _ A)
  gatherWork : ∀ r ∈ gs, r.events.length = 28 ∧ r.probes = 3
  rank : let f := after (after (after m (eventLog cs)) (eventLog ls)) (eventLog gs)
    let v := PortRankRAM.visit cap
    SlotOwners.FilledRun ((template v 0).instantiate w R).program (1+v.length) (cap+4) v.length A dest
      (fun j ↦ PortRankRAM.result R f (Fin.ofNat _ j) cap) f rs
  keys : let f := after (after (after (after m (eventLog cs)) (eventLog ls)) (eventLog gs)) (eventLog rs)
    ∀ e : OldArc X.Base a g, f ((p 10).val+(arcs e).val) =
      Fin.ofNat _ (keyAt X.baseIndex (bothThick X.slots X.baseIndex e) e)
  frame : ∀ addr,
    (∀ (t : Fin 2) (i : Word w), i.val < A → addr ≠ outAddr p t i) →
    OutsidePreimageWrites q addr → addr < out.val → addr < dest.val →
    after (after (after (after m (eventLog cs)) (eventLog ls)) (eventLog gs)) (eventLog rs) addr = m addr
  cost : RAMBuckets.cost Report.probes cs + RAMBuckets.cost Report.probes ls +
    RAMBuckets.cost Report.probes gs + RAMBuckets.cost Report.probes rs = (cap+23)*A

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkMotifAbsolute
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute role-table identifiers in dense CD piece order

A source port gives its residual lane by division by the old degree and
reduction modulo the lane radix. Append this lane to its normalized CD key
and scatter the resulting word by classified owner and sorted rank. The
preceding rectangle receives the thick wires' auxiliary words. The CD
rectangle has one entry for every motif and no holes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.MotifAbsolute

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData
open BundleLists BundleKeys BundleWidthScatter

variable {w : ℕ}

/-- Chronological trace for one absolute-identifier scatter, with the three observed source
words, the write to the classified row, and the intervening ticks. -/
def events (p : Fin 7 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  let q := columns p
  let read (t : Fin 3) := Event.read (source q t i) (m (source q t i).val)
  [.tick,.tick,.tick,read 0,.tick,.tick,read 1,.tick,.tick,read 2,
   .tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,
   .write (outAddress q m i) (payload p i (width q m i)),.tick,.tick]

variable {V H Tag L : Type} {d c n : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]

variable {a g N : ℕ} (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin N)

local notation "P" => orderedDyadicPacking G order
local notation "arcs" => oldArcOrder (a := a) (g := g) order
local notation "sites" => Shrink.packedIndex (a := a) (g := g) order

/-- Read all three columns at the physical port. The normalized key is needed
only on a CD port. Thick scratch words may have arbitrary values. -/
structure Inputs (p : Fin 7 → Word w) (initial : Memory w) (cd : (P).BundleNumbering) (dd : (P).ThickNumbering) : Prop where
  owners : ∀ e, initial (source (columns p) 0 (arcWord arcs e)).val = word (bucketIndex sites (bucketOf P e)).val
  ranks : ∀ e, initial (source (columns p) 1 (arcWord arcs e)).val = word (rankOf P cd dd e)
  keys : ∀ e : (P).Motif, initial (source (columns p) 2 (arcWord arcs e.1)).val = word (keyAt order false e.1)

end CompressorRecords.MotifAbsolute

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online row planners for the shrinking motif gather and selection

Both phases visit one row per CD occurrence. The packed AB width and offset
rectangles precede the dense pair array, followed by the selected term rows.
The sorted CD widths occupy the second half of the sorted-width rectangle.
The planner obtains its shape scalars and allocation heads from level expressions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermRecipe

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe Compression Compression.PackingData MotifConversion MotifGrid MotifBlocks
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.Compression.PackingData (pieces_arithmetic)

variable (a stride : ℕ) (I : Inputs)

variable {k : Type*} [_root_.Field k] {H' : ℝ} (F : FixedBlock k ShrinkMotif.demandSource ShrinkMotif.demandTarget
  ShrinkMotif.supply (realWidths ShrinkMotif.demandMass) (realWidths ShrinkMotif.supplyMass) (31/16) H')
variable (supply : Fin 8 ≃ Bool × Fin 4)

variable {a} {g w : ℕ} (X : State a (packingLaneBits a g))

/-- The concrete number of packed bundles in this input state for the given degree and residual
lane exponents. -/
abbrev B := BundleKeys.numBundles (N X) a g
/-- The concrete number of dense motif rows, equal to the bundle count times the number of
ranks per bundle. -/
abbrev M := B X * ranks a

/-- The chosen physical interval indexes every motif exactly once. -/
theorem count_card : M X = ShrinkTermInputs.motifCount X :=
  ((Fintype.card_congr (ShrinkMotifOrder.stateNumber X)).trans (Fintype.card_fin _)).symm

variable (pub : Fin 5 → BurstRAM.Word w) (state : BurstRAM.Word w) (mem : Memory w)

variable {sorted : Fin 5 → BurstRAM.Word w} {abStart : ℕ} (h : Describes I X pub state mem sorted abStart)
local notation "ev" => Expr.eval pub state mem

include h in
theorem eval_bundles : ev (bundles a I) = (B X : BurstRAM.Word w) := by
  simp only [bundles,Expr.mul,Expr.eval,BinaryOp.eval,h.vertices,h.degree,h.residual,← Nat.cast_mul]; rfl

include h in
theorem eval_count : ev (count a I) = (M X : BurstRAM.Word w) := by
  change ev (bundles a I) * (ranks a : BurstRAM.Word w) = _
  rw [eval_bundles I X pub state mem h,Nat.cast_mul]

include h in
theorem eval_dense : ev (dense a I) = ((abStart+2*M X : ℕ) : BurstRAM.Word w) := by
  change ev I.abStart + 2*ev (count a I) = _
  simp only [h.abHead,eval_count I X pub state mem h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

include h in
theorem eval_term : ev (term a I) = ((abStart+2*M X+2*M X : ℕ) : BurstRAM.Word w) := by
  change ev (dense a I) + 2*ev (count a I) = _
  simp only [eval_dense I X pub state mem h,eval_count I X pub state mem h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

end CompressorRecords.ShrinkTermRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense shrinking visits between greedy preparation and term selection

The preliminary placement uses layout zero. Classification, append, gather
and rank work in the dyadic rank arena. After ranking, its gathered-key
rectangle becomes the absolute motif ID rectangle. Sorted widths, the two
prefixes and AB pieces occupy the consecutive width arena. The resulting
heads are the inputs to the motif demand and term planners.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable (step a : ℕ) (origin : Expr)

variable (shape : DescriptorSpace.Shape)


section Readback

variable {step a shape origin} {g w : ℕ} (X : State a (packingLaneBits a g))
variable {pub : Fin 5 → Word w} {state : Word w} {m : Memory w} {T : IncidenceDirectory w} {start : ℕ}

local notation "ev" => Expr.eval pub state m
local notation "S" => (Fintype.card X.Base * 2^(packingLaneBits a g) : ℕ)
local notation "Z" => ShrinkInput.plan X start
local notation "sh" => ShrinkInput.placementBank X T start
local notation "W" => ShrinkInput.widthBase X start

/-- Each expression in the setup uses the input level's published scalars and
the greedy arena already installed at the supplied origin. -/
structure Reads (X : State a (packingLaneBits a g)) (shape : DescriptorSpace.Shape) (step : ℕ)
    (origin : Expr) (pub : Fin 5 → Word w) (state : Word w) (m : Memory w)
    (start : ℕ) (T : IncidenceDirectory w) : Prop extends
    GreedyLevelPlan.Reads shape step a origin pub state m (Fintype.card X.Base) g start T where
  lanes : (LevelFields.lanes step).eval pub state m = ((2^(packingLaneBits a g) : ℕ) : Word w)

variable (h : Reads X shape step origin pub state m start T)

include h in
theorem eval_sites : ev (LevelFields.sites step) = (S : Word w) := by
  change ev (LevelFields.vertices step)*ev (LevelFields.lanes step) = _
  rw [h.vertices,h.lanes,Nat.cast_mul]

include h in
theorem eval_slots : ev (LevelFields.slots step) = ((Z).A : Word w) := by
  change ev (LevelFields.sites step)*ev (LevelFields.degree step) = ((S*2^a : ℕ) : Word w)
  simp only [eval_sites X h,h.degree,Nat.cast_mul]

include h in
theorem eval_bundles : ev (bundles step a) = ((Z).B : Word w) := by
  change (ev (LevelFields.vertices step)*(((2^(Shrink.J a) : ℕ) : Word w)*ev (LevelFields.residualLanes step)))*ev (LevelFields.degree step) = _
  rw [h.vertices,h.residual,h.degree,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul]; rfl

/-- Evaluation of the bundle-plan expressions yields the physical placement columns, rank-arena
addresses and capacities for this input graph. -/
structure HeadValues (X : State a (packingLaneBits a g)) (step : ℕ) (origin : Expr)
    (pub : Fin 5 → Word w) (state : Word w) (m : Memory w) (start : ℕ) : Prop where
  placement (j : Fin 4) : Expr.eval pub state m (placementColumn step a origin j) = ((ShrinkInput.placementBase X start+j.val*(Fintype.card X.Base*2^(packingLaneBits a g)) : ℕ) : Word w)
  owner : Expr.eval pub state m (owner step a origin) = ((ShrinkInput.plan X start).owner : Word w)
  key : Expr.eval pub state m (key step a origin) = ((ShrinkInput.plan X start).key : Word w)
  counts : Expr.eval pub state m (counts step a origin) = ((ShrinkInput.plan X start).counts : Word w)
  bucketCount : Expr.eval pub state m (bucketCount step a) = ((2*(ShrinkInput.plan X start).B : ℕ) : Word w)
  ids : Expr.eval pub state m (ids step a origin) = ((ShrinkInput.plan X start).ids : Word w)
  rectangle : Expr.eval pub state m (rectangle step a) = ((ShrinkInput.plan X start).rectangleSize : Word w)
  gathered : Expr.eval pub state m (gathered step a origin) = ((ShrinkInput.plan X start).gathered : Word w)
  ranks : Expr.eval pub state m (ranks step a origin) = ((ShrinkInput.plan X start).ranks : Word w)
  sorted : Expr.eval pub state m (sorted step a origin) = (ShrinkInput.widthBase X start : Word w)
  blockSize : Expr.eval pub state m (blockSize step a) = (((ShrinkInput.plan X start).B*(ShrinkInput.plan X start).Q : ℕ) : Word w)
  absoluteCD : Expr.eval pub state m (absoluteCD step a origin) = (((ShrinkInput.plan X start).gathered + (ShrinkInput.plan X start).B*(ShrinkInput.plan X start).Q : ℕ) : Word w)

include h in
theorem head_values : HeadValues X step origin pub state m start := by
  have pre : ev (preliminary step a origin) = (ShrinkInput.placementBase X start : Word w) :=
    GreedyLevelPlan.eval_greedyStop h.toReads
  have ho : ev (owner step a origin) = ((Z).owner : Word w) := by
    rw [owner,eval_add,eval_mul,eval_lit,pre,eval_sites X h,← Nat.cast_mul,← Nat.cast_add]; rfl
  have hk : ev (key step a origin) = ((Z).key : Word w) := by
    rw [key,eval_add,ho,eval_slots X h,← Nat.cast_add]; rfl
  have hc : ev (counts step a origin) = ((Z).counts : Word w) := by
    rw [counts,eval_add,ho,eval_mul,eval_lit,eval_slots X h,← Nat.cast_mul,← Nat.cast_add]; rfl
  have hb : ev (bucketCount step a) = ((2*(Z).B : ℕ) : Word w) := by
    rw [bucketCount,eval_mul,eval_lit,eval_bundles X h,Nat.cast_mul]
  have hi : ev (ids step a origin) = ((Z).ids : Word w) := by rw [ids,eval_add,hc,hb,← Nat.cast_add]; rfl
  have rect : ev (rectangle step a) = ((Z).rectangleSize : Word w) := by
    rw [rectangle,eval_mul,hb,eval_lit,← Nat.cast_mul]
  have hg : ev (gathered step a origin) = ((Z).gathered : Word w) := by
    rw [gathered,eval_add,hi,rect,← Nat.cast_add]; rfl
  have hr : ev (ranks step a origin) = ((Z).ranks : Word w) := by
    rw [ranks,eval_add,hg,rect,← Nat.cast_add]; rfl
  have hs : ev (sorted step a origin) = (W : Word w) := by
    rw [sorted,eval_add,hr,eval_slots X h,← Nat.cast_add]; rfl
  have block : ev (blockSize step a) = (((Z).B*(Z).Q : ℕ) : Word w) := by
    rw [blockSize,eval_mul,eval_bundles X h,eval_lit,← Nat.cast_mul]
  refine ⟨?_,ho,hk,hc,hb,hi,rect,hg,hr,hs,block,?_⟩
  · intro j
    simp only [placementColumn,eval_add,pre,eval_mul,eval_lit,eval_sites X h,Nat.cast_add,Nat.cast_mul]
  · rw [absoluteCD,eval_add,hg,block,Nat.cast_add]

include h in
theorem placement_bank : (fun i ↦ ev (placementParams shape step a origin i)) = sh := by
  have heads := head_values X h
  have off := GreedyLevelPlan.eval_offsetBase h.toReads
  funext i
  fin_cases i
  · exact h.residual
  · rfl
  · exact h.degree
  · rfl
  · rfl
  · rfl
  · exact h.origin
  · exact off
  · exact h.incidence 0
  · exact h.incidence 2
  · exact heads.placement 0
  · exact heads.placement 1
  · exact heads.placement 2
  · exact heads.placement 3

end Readback

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOutputLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The six shared columns of a shrinking output

The sorted slot pass already writes the base mate and displacement. Allocate
the base inverse, actual forward and inverse, and outgoing widths in the
following address ranges. Their lengths are the actual numbers of base or
lifted slots. The full six-column directory then supplies subsequent passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open SlotLevel BurstRAM Compression Slots

variable (s : Shape) (h : Heads)

/-- Assemble the six public column addresses for the next state's base mates, displacements,
actual mates, and widths. -/
def directory (w : ℕ) : IncidenceDirectory w :=
  ⟨Fin.ofNat _ (targetsHead s h),Fin.ofNat _ (inverseBaseHead s h),Fin.ofNat _ (shiftsHead s h),
    Fin.ofNat _ (outHead s h),Fin.ofNat _ (inHead s h),Fin.ofNat _ (widthHead s h)⟩

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical immediate-preimage rows of a degree refresh

The promoted port keeps its old site ordinal. One reset call per site
writes its owner, the singleton list length and the old identifier in
the corresponding child row. The resulting tables feed the same traversal
reader as the shrinking placement tables. The scan initializes each live
cell explicitly, irrespective of its initial contents.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPlacement

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem unique {p : Fin 6 → Word w} {N : ℕ} (reg : RowRegions p)
    (h₀ : (p 0).val = N) (h₂ : (p 2).val = N) (h₄ : (p 4).val = 1)
    {c d : Fin 3} {i j : ℕ} (hi : i<N) (hj : j<N) :
    (cell p c (Fin.ofNat _ i)).val = (cell p d (Fin.ofNat _ j)).val ↔ c=d ∧ i=j := by
  rw [cell_val reg h₀ h₂ h₄ _ _ hi,cell_val reg h₀ h₂ h₄ _ _ hj]
  have hbase := reg.ownersBeforeCounts
  have hcount := reg.countsBeforeRows
  rw [h₀] at hbase; rw [h₂] at hcount
  fin_cases c <;> fin_cases d <;> simp [bank] <;> omega

theorem written {p : Fin 6 → Word w} {N : ℕ} (reg : RowRegions p)
    (h₀ : (p 0).val = N) (h₂ : (p 2).val = N) (h₄ : (p 4).val = 1)
    (m : Memory w) (i : ℕ) (hi : i<N) (c : Fin 3) :
    after m (events p (Fin.ofNat _ i)) (cell p c (Fin.ofNat _ i)).val = value c (Fin.ofNat _ i) := by
  have heq (a b : Fin 3) : (cell p a (Fin.ofNat _ i)).val = (cell p b (Fin.ofNat _ i)).val ↔ a=b := by
    rw [unique reg h₀ h₂ h₄ hi hi]; simp
  have heq' (a b : Fin 3) : (cell p a (i : Word w)).val = (cell p b (i : Word w)).val ↔ a=b := heq a b
  fin_cases c <;> simp (config := {decide := true}) [after,events,update,writeMemory,value,heq']

theorem scan_fields {p : Fin 6 → Word w} {N : ℕ} (reg : RowRegions p)
    (h₀ : (p 0).val = N) (h₂ : (p 2).val = N) (h₄ : (p 4).val = 1) (m : Memory w)
    (k n : ℕ) (hk : k+n ≤ N) :
    let out := after m (eventLog (log p k n))
    (∀ i, k ≤ i → i < k+n → ∀ c, out (cell p c (Fin.ofNat _ i)).val = value c (Fin.ofNat _ i)) ∧
    (∀ addr, (∀ i, k ≤ i → i < k+n → ∀ c, addr ≠ (cell p c (Fin.ofNat _ i)).val) → out addr = m addr) := by
  induction n generalizing k m with
  | zero => exact ⟨fun i h h' => by omega,fun _ _ ↦ rfl⟩
  | succ n ih =>
    let mid := after m (events p (Fin.ofNat _ k))
    have hs := ih mid (k+1) (by omega)
    intro out
    change (∀ i, _ → _ → ∀ c, after mid (eventLog (log p (k+1) n)) _ = _) ∧
      ∀ addr, _ → after mid (eventLog (log p (k+1) n)) addr = _
    constructor
    · intro i hi hj c
      rcases eq_or_lt_of_le hi with rfl | hgt
      · rw [hs.2]
        · exact written reg h₀ h₂ h₄ m _ (by omega) c
        · intro j hj₁ hj₂ d he
          have same := (unique reg h₀ h₂ h₄ (by omega) (by omega)).mp he
          omega
      · exact hs.1 i hgt (by omega) c
    · intro addr ha
      rw [hs.2 addr (fun i hi hj c ↦ ha i (by omega) (by omega) c)]
      exact saved p m _ _ (ha k le_rfl (by omega))

/-- The post-memory has the complete ordered list at each new identifier,
and every address outside the three placement arrays keeps its old value. -/
theorem collected {p : Fin 6 → Word w} {N : ℕ} (reg : RowRegions p)
    (h₀ : (p 0).val = N) (h₂ : (p 2).val = N) (h₄ : (p 4).val = 1) (m : Memory w) :
    let out := after m (eventLog (log p 0 N))
    PreimagesAt p id out N ∧
    ∀ addr, (∀ i < N, ∀ c, addr ≠ (cell p c (Fin.ofNat _ i)).val) → out addr = m addr := by
  intro out
  obtain ⟨fields,keep⟩ := scan_fields reg h₀ h₂ h₄ m 0 N (by omega)
  simp only [Nat.zero_add] at fields keep
  refine ⟨⟨?_,?_⟩,fun addr h ↦ keep addr (fun i _ hi ↦ h i hi)⟩
  · intro i hi
    have h := fields i.val (Nat.zero_le _) ((show i.val < (p 0).val from hi).trans_eq h₀) 0
    simpa [ownerAt,cell,bank,value,Fin.ofNat_eq_cast,Fin.cast_val_eq_self] using h
  · intro i hi
    have h := (show i.val < (p 2).val from hi).trans_eq h₂
    have hcap : p 4 = 1 := Fin.ext (h₄.trans (Nat.mod_eq_of_lt (h₄ ▸ (p 4).isLt)).symm)
    have hcount := fields i.val (Nat.zero_le _) h 1
    have hrow := fields i.val (Nat.zero_le _) h 2
    simp only [Fin.ofNat_eq_cast,Fin.cast_val_eq_self] at hcount hrow
    rw [preimage_singleton (h₂ ▸ (p 2).isLt.le) i h]
    refine ⟨?_,?_⟩
    · change (out (cell p 1 i).val).val = 1
      change out (cell p 1 i).val = 1 at hcount
      rw [hcount]; exact Nat.mod_eq_of_lt (h₄.ge.trans_lt (p 4).isLt)
    · intro z
      have hz : z.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show z.val < 1 from z.isLt))
      simpa [rowAt,hcap,hz,cell,bank,value] using hrow

end CompressorRecords.RefreshPlacement

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkLevelSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear external address ranges of a selected shrinking level

Each coefficient uses the fixed input and output degree exponents. The areas
for demand slices, surviving slices, and sorted slots can be assigned their
own table heads. The bound for the contiguous construction starts the supply
and slot arrays after the selected child-preimage rows.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkLevelSpace

open BurstRAM Compression Compression.PackingData Compression.ShrinkMotif
open SlotLevel ShrinkSlots

variable {a b g w : ℕ} (X : State a (packingLaneBits a g))

theorem packed_le : ShrinkPreimages.newCount X ≤ X.positions := by
  rw [← positions_eq X]
  change Fintype.card X.Base*(2^(Shrink.J a)*2^g) ≤ Fintype.card X.Base*2^(packingLaneBits a g)
  apply Nat.mul_le_mul_left
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right Nat.zero_lt_two (by unfold packingLaneBits Shrink.J; omega)

theorem absolute_eq : ShrinkOutput.absoluteCount X = X.positions*2^a :=
  (DemandRAM.count_eq X).symm.trans (congrArg (·*2^a) (positions_eq X))

theorem motif_le : ShrinkOutput.motifCount X ≤ X.positions*(2^a*ShrinkRankSpace.cap a) := by
  change ShrinkPreimages.newCount X*2^a*ShrinkRankSpace.cap a ≤ _
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (packed_le X)

theorem input_stop (start : ℕ) : ShrinkInput.stop X start ≤ start+X.positions*inputRate a := by
  let d := 2^a
  let Q := ShrinkRankSpace.cap a
  let t := Greedy.WalkLayout.tagCount d
  let P := X.positions
  let V := Fintype.card X.Base
  let B := ShrinkPreimages.newCount X*d
  have hV : V ≤ P := by
    change Fintype.card X.Base ≤ X.positions
    rw [← positions_eq X]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hb : B ≤ P*d := Nat.mul_le_mul_right _ (packed_le X)
  have hbase : ShrinkInput.placementBase X start = start+V*(6+3*d+4*t)+1 :=
    GreedyArena.greedyStop_eq ..
  have hrank : ShrinkInput.rankBase X start = ShrinkInput.placementBase X start+4*P :=
    congrArg (fun n => ShrinkInput.placementBase X start+4*n) (positions_eq X)
  let r := ShrinkInput.plan X start
  have ha : r.A = P*d := congrArg (·*d) (positions_eq X)
  have eqn : ShrinkInput.stop X start =
      ShrinkInput.rankBase X start + 3*r.A + 4*B + 10*B*Q := by
    change (((((ShrinkInput.rankBase X start+2*r.A)+2*B)+(2*B)*Q)+(2*B)*Q)+r.A)+6*(B*Q)+2*B = _
    ring
  rw [eqn,hrank,hbase,ha]
  change _ ≤ start+P*(11+10*d+4*t+10*d*Q)
  linarith only [Nat.mul_le_mul_right (6+3*d+4*t) hV,Nat.mul_le_mul_right Q hb,hb,X.positions_pos]

theorem term_end (start stride : ℕ) :
    ShrinkInput.termEnd X start stride ≤ start+X.positions*termRate a stride := by
  let M := ShrinkOutput.motifCount X
  change ShrinkInput.stop X start+2*M+M*stride ≤ _
  have hm : M ≤ X.positions*(2^a*ShrinkRankSpace.cap a) := motif_le X
  unfold termRate
  linarith only [input_stop X start,hm,Nat.mul_le_mul_right stride hm]

theorem ab_end (first : ℕ) :
    first+ShrinkTermSelection.bundles X*IndexedStarts.capacity (2^(Shrink.colors a)*2^a/4)
      (ShrinkRankSpace.cap a)
      ≤ first+X.positions*abRate a := by
  apply Nat.add_le_add_left
  change (ShrinkPreimages.newCount X*2^a)*_ ≤ X.positions*(2^a*_)
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (packed_le X)

theorem surviving_end (width : ℕ) :
    ShrinkOutput.slotsBase X width (levelShape (b := b) X) ≤ width+X.positions*survivingRate a
      b := by
  let S := subdivisionSum a b
  change width+(ShrinkOutput.absoluteCount X*4)*S+(ShrinkOutput.motifCount X*4)*(5+7*S) ≤ _
  rw [absolute_eq X]
  unfold survivingRate
  change _ ≤ width+X.positions*(4*2^a*S+4*2^a*ShrinkRankSpace.cap a*(5+7*S))
  linarith only [Nat.mul_le_mul_right (4*(5+7*S)) (motif_le X)]

theorem slot_end (role start : ℕ) :
    let s := levelShape (b := b) X
    finish s (ShrinkOutput.heads s role start) ≤ start+X.positions*slotRate a b := by
  intro s
  let P := sites s
  let U := 4*s.oldDegree*(2^s.colors*s.oldDegree)*(∑ t,s.subdivisions t)
  let J := U+pad s
  have hg : genuineCount s = P*(2*U) := by dsimp [P,genuineCount,sites,Slots.keyCount,U] <;> ring
  have hd : dummyCount s = P*(2*pad s) := by dsimp [P,dummyCount,sites] <;> ring
  have hf : fields s = P*(2*J) := by rw [← counts_add,hg,hd]; dsimp [J] <;> ring
  have ho : owners s = 2*P := Nat.mul_comm ..
  have hl : 1 ≤ s.lanes := Nat.two_pow_pos g
  have hb : baseArcs s ≤ P*s.newDegree := by
    change s.bases*s.tags*s.newDegree ≤ s.bases*(s.tags*s.lanes)*s.newDegree
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hl)
  have hp : 0 < P := Nat.mul_pos Fintype.card_pos (Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.two_pow_pos _))
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right (slotRate a b) (packed_le X)) start)
  change _ ≤ start+P*(15+6*J+(8+2*J)*s.newDegree)
  change start+8+P+4+fields s+(owners s+fields s)+(owners s+fields s)*s.newDegree+fields s+
    baseArcs s+baseArcs s+baseArcs s+P*s.newDegree+P*s.newDegree+P*s.newDegree ≤ _
  rw [hf,ho]
  linarith only [hb,hp]

end CompressorRecords.ShrinkLevelSpace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The online descriptor program for a fixed compression template

The initial four visits publish the cursor counts, construct its incidence
table and mark its role. One block contains the prescribed shrinking
substeps in increasing order and one degree refresh. Every phase computes
its operands from the live RAM. The script depends on the fixed compressor
template. The input size, iteration count and choices enter through RAM
and the branch tapes.

Table zero holds the greedy, rank, term and selected placement data of a
shrink, or the packed allocation of a refresh. Tables one through five
hold the AB intersections, surviving width and interval rows, sorted-slot
workspace, refresh preimages, and shrink resident tables, respectively.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockProgram

open BurstRAM PhaseRecipe BlockPlanner Compression DescriptorSpace
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem layout_arity (base positions blocks : ℕ) :
    (layout B base positions blocks).shape.arity = Schedule.arity (script B).catalog := rfl

end CompressorRecords.BlockProgram

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockIndex
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selector visits in the fixed chronological block

A shrinking selector follows its header, greedy, bundle and dense demand
passes. A refresh selector follows its header, three segment scans and all
tie demands. The ordinal formulas below locate the same native worker in
every repeated block and identify its compiled calendar phase.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockIndex

open PhaseRecipe BlockPlanner Compression

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- The term-selection stage of the degree refresh, evaluated from its published level inputs. -/
def refreshSelector : Visit :=
  RefreshBlockPlan.stage B (RefreshBlockPlan.input (BlockProgram.geometry B) S.steps (0 : Fin 6))
    .term

def refreshStages : Focus (PortRefresh.LevelRecipe.order (RefreshBlockPlan.shape B)) := by
  let s := RefreshBlockPlan.shape B
  refine ⟨[.gather,.bundles,.offsets] ++ (List.finRange s.ties).map .demand, .term,
    .supply :: (List.finRange (s.ports*s.dH)).map .rom ++ (List.finRange s.degree).map .slot
      ++ [.base],?_⟩
  simp only [PortRefresh.LevelRecipe.order,List.append_assoc,List.cons_append,List.nil_append,s]

/-- The occurrence of the term selector in the complete degree-refresh visit list. -/
def refresh : Focus (BlockProgram.refresh B) :=
  let native := mapFocus (RefreshBlockPlan.stage B (RefreshBlockPlan.input
    (BlockProgram.geometry B) S.steps (0 : Fin 6)))
    (refreshStages B)
  ((((Focus.prepend _ (native.append _)).append _).append _).append _).append _

/-- The occurrence of the refresh selector in the complete block after all shrinking visits. -/
def blockRefresh : Focus (BlockProgram.block B) :=
  Focus.prepend ((List.finRange S.steps).flatMap (BlockProgram.shrink B)) (refresh B)

end CompressorRecords.BlockIndex

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScriptWindow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Embedding a contiguous native substep in the fixed block program

A window identifies each occurrence by its ordinal inside the complete
static block. Equal worker tables can occur many times. An indexed map
of a chronological source walk retains this distinction while keeping
the original input memories, tapes and reports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule

namespace BlockPlanner

namespace Window

variable {A : Script} {visits : List Visit} (W : Window A visits)

theorem visit (i : Fin visits.length) : A.visit (W.index i) = visits[i.val] := by
  rw [index,A.block_visit]
  change A.block[W.before.length+i.val]'_ = _
  erw [List.getElem_of_eq W.block]
  rw [List.getElem_append_left (by simp only [List.length_append]; have := i.isLt; omega)]
  rw [List.getElem_append_right (by omega)]
  simp

end Window
end BlockPlanner

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockGroups
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Windows for source runs in the online descriptor script

Each native source trace occupies a contiguous range in the fixed block.
The windows identify the worker for each visit and its ordinal among all
the heterogeneous substeps. They can be applied to the source packets
without numbering the repeated instances of the same instruction table by hand.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockGroups

open PhaseRecipe BlockPlanner Compression

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- The twelve consecutive visit groups of shrinking step `i`, in their order in the compiled
block. -/
def parts (i : Fin S.steps) : List (List Visit) :=
  let step := i.val
  let a := ShrinkBlockInputs.a i
  let F := BlockProgram.geometry B
  let arena := BlockProgram.arena B step
  let origin := arena 0
  let chosen := ShrinkBlockInputs.selectedInputs B F i origin
  let absolute := ShrinkBundlePlan.absoluteCD step a origin
  [BlockHeaderPlan.substep F step (.shrink a (ShrinkBlockInputs.b i)),
   GreedyLevelPlan.visits F step a origin,
   ShrinkBundlePlan.visits F step a origin,
   ShrinkBlockInputs.termVisits B i origin,
   SelectedPlan.visits chosen a,
   ShrinkResidentsPlan.visits chosen (arena 5) (LevelFields.atLevel step) absolute a,
   BlockSlices.intersections i origin (arena 1),
   BlockSlices.surviving B F i origin (arena 2),
   ShrinkBlockInputs.slots B F i origin (arena 3) (arena 2),
   BlockMetadata.visits F step B.recordLimit (slotDegree S) .shrink (.shrink a chosen),
   BlockProgram.termPointers step chosen.termBase (.lit chosen.termStride)
     (SelectedPlan.layout chosen) absolute,
   BlockDataHeads.visits B F i origin (arena 1) (arena 2) (arena 3)]

theorem parts_length (i : Fin S.steps) : (parts B i).length = 12 := rfl

theorem parts_flatten (i : Fin S.steps) : (parts B i).flatten = BlockProgram.shrink B i := by
  simp only [parts,BlockProgram.shrink,ShrinkBlockInputs.beforeSlices,BlockSlices.visits,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]

/-- The seven consecutive groups of the degree refresh, from header publication through the
successor pointer. -/
def refreshParts : List (List Visit) :=
  let step := S.steps
  let F := BlockProgram.geometry B
  let arena := BlockProgram.arena B step
  let p := RefreshBlockPlan.input F step (0 : Fin 6)
  let s := RefreshBlockPlan.shape B
  [BlockHeaderPlan.substep F step (.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent),
   (PortRefresh.LevelRecipe.order s).map (RefreshBlockPlan.stage B p),
   List.ofFn (RefreshBlockPlan.copyColumn B F step p),
   [BlockProgram.refreshPlacement step (arena 4)],
   BlockMetadata.visits F step B.recordLimit (slotDegree S) .refresh (.refresh step (arena 4)),
   BlockProgram.termPointers step (PortRefresh.LevelRecipe.termStart s p) (.lit s.stride) (.lit 0)
     (.lit 0),
   [BlockPlanner.publish (LevelFields.address step 40) (LevelFields.atLevel (step+1))]]

theorem refreshParts_length : (refreshParts B).length = 7 := rfl

theorem refreshParts_flatten : (refreshParts B).flatten = BlockProgram.refresh B := by
  simp only [refreshParts,BlockProgram.refresh,RefreshBlockPlan.visits,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.append_assoc]

/-- Restrict a script window to its indexed subgroup, moving earlier and later groups into the
surrounding prefix and suffix. -/
def within {A : Script} {body : List Visit} (W : Window A body) (groups : List (List Visit))
    (h : groups.flatten = body) (j : Fin groups.length) : Window A groups[j.val] where
  before := W.before ++ (groups.take j.val).flatten
  after := (groups.drop (j.val+1)).flatten ++ W.after
  block := by
    calc
      A.block = W.before ++ body ++ W.after := W.block
      _ = W.before ++ groups.flatten ++ W.after := congrArg (fun xs ↦ W.before ++ xs ++ W.after)
        h.symm
      _ = _ := by rw [split_groups groups j]; simp only [List.append_assoc]

/-- The terminal window of a block, containing the refresh after all shrinking steps. -/
def refreshWindow : Window (BlockProgram.script B) (BlockProgram.refresh B) :=
  ⟨(List.finRange S.steps).flatMap (BlockProgram.shrink B),[],(List.append_nil _).symm⟩

/-- Locate one of the seven visit groups of the degree refresh in the global script. -/
def refresh (j : Fin 7) : Window (BlockProgram.script B) ((refreshParts B)[j.val]'j.isLt) :=
  within (refreshWindow B) (refreshParts B) (refreshParts_flatten B) j

end CompressorRecords.BlockGroups

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPassTimeline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical pass intervals in the repeated block calendar

Each shrinking substep and degree refresh occupies its own window in the
fixed block script. Their absolute row intervals concatenate from the end
of the initial cursor setup through the exclusive calendar bound.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.PassTimeline

open Compression BlockPlanner

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k}

/-- Concrete visits installed by this occurrence of the shrinking or refresh pass. -/
def Located.visits (z : Located S.steps) (B : S.Templates) : List Visit :=
  match z.pass with | .shrink i => BlockProgram.shrink B i | .refresh => BlockProgram.refresh B

end CompressorRecords.PassTimeline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWorkspaceIntervals
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framed descriptor intervals and the terminal calendar call -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule BranchSegments BlockPlanner DescriptorSpace
open scoped Fin.CommRing

variable {w cap : ℕ}

namespace OnlineWorkspace

variable (A : Script) (pub : Fin 11 → Word w)
local notation "pt" => Workspace.ports (arity A.catalog) (pub 2)
local notation "prog" => program A.plan pub
variable {m : Memory w} (bounds : Online.Run.ControlBounds A.plan cap (w := w))
variable (htag : m (Workspace.ports (arity A.catalog) (pub 2)).tag.val =
    LiveStageLink.tagWord w (Online.calendarIndex A.size A.size)) (steps : List (Online.Run.Step A.size A.size w))
variable (valid : Online.Run.Interval A.plan (Workspace.ports (arity A.catalog) (pub 2)) cap m steps)
variable (stable : SourceBankFrame.Stable ((pub 2).val+6) m (Online.Run.intervalLog A.plan (Workspace.ports (arity A.catalog) (pub 2)) m steps))
variable (bank : Workspace.Installed (arity A.catalog) (pub 2) m)

/-- The one final framed calendar call executes its empty tape and halts. -/
def terminalSegment (stop : m (pt).rows.val ≤ m (pt).ordinal.val) : Segment prog (cap+24) (some 0) m where
  bits := [[]]
  logs := [Workspace.report (pub 2) m (Online.linked pt (Online.calendarIndex A.size A.size)
    (LevelCalendar.closedReport (pt).data m))]
  run := by
    have hc := Online.calendar_stop A.plan pt 0 m htag bounds.tags stop (by have := bounds.calendar; omega : _ ≤ cap)
    rw [runSegment,execute_dispatch A.plan pub 0 m [] _ bank,Nat.add_sub_cancel,hc]
    rfl

end OnlineWorkspace
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalScanDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directory witnesses from native placement scans

The physical owner computation may implement the selected placement by a
different function on unused word values. On all live identifiers the two
ordered scans agree, giving the exact input directory to the row worker.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open BurstRAM CompressorRecords LocalHistory NetworkKernel Compression
open scoped Fin.CommRing

variable {w : ℕ} {A : Type*} [CommRing A] {N : Network} (t : Term A N)

theorem siteWord_entry {I : Type} (o : Order I) (x : Word w) (h : x.val < o.length) :
    siteWord w o (o.entries ⟨x.val, h⟩) = x := by
  apply Fin.ext
  simp [siteWord]

open _root_.OAI.Computability.VPVNP.PairSimulation.TraversalRows (placementLayer)

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPublishedHeadsRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native publication of consecutive DFS header words

Each published head executes one fixed six-instruction write and returns its
cursor at one. The following source packet evaluates its operands on the
memory left by that write. The frame and readback proofs ensure that each
value is the one computed from the original graph and its arena pointers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace PhaseRecipe BlockPlanner BlockHeaderRun SourceTransport SourceOnline
open scoped Fin.CommRing

variable {w N : ℕ}

/-- Native six-event report for publishing one word at a specified address and returning cursor
one. -/
def report (dest value : Word w) : Report w :=
  ⟨[.tick,.tick,.tick,.write dest value,.tick,.tick],some 1⟩

/-- Memory after the fixed ordered publication, expressed solely using the
original graph operands and the destination block. -/
def image (pub : Fin 5 → Word w) (state : Word w) (original : Memory w) (base : ℕ) (rhs : Fin N → Expr) :=
  after original (eventLog (List.ofFn fun j : Fin N ↦ report ((base+j.val : ℕ) : Word w)
    ((rhs j).eval pub state original)))

variable (L : Layout) (pub : Fin 5 → Word w) (state : Word w) (original : Memory w)
    (base : ℕ) (dst rhs : Fin N → Expr)

local notation "stage" => (fun j ↦ publish (dst j) (rhs j))
local notation "packet" => (fun j : Fin N ↦ report ((base + Fin.val j : ℕ) : Word w) (Expr.eval pub state original (rhs j)))
local notation "kernel" => (fun v m rs ↦ HeaderPacket.Run L pub state v m rs 7 [[]])

variable (hw : 1 < 2^w) (data : levelStart L 0 ≤ base) (fit : base+N ≤ 2^w)
    (stable : ∀ m, Agree (Outside base N) m original → ∀ j : Fin N,
      (dst j).eval pub state m = ((base+j.val : ℕ) : Word w) ∧
      (rhs j).eval pub state m = (rhs j).eval pub state original)

/-- A complete contiguous publication supplies a chronological native source
walk, the fourteen/four/one-word readback and the frame of every other cell. -/
structure Published : Prop where
  walk : SourceWalk kernel (List.ofFn stage) original (List.ofFn packet)
  stored (j : Fin N) : after original (eventLog (List.ofFn packet)) (base+j.val) =
    (rhs j).eval pub state original
  outside (a : ℕ) : Outside base N a → after original (eventLog (List.ofFn packet)) a = original a

end CompressorRecords.PublishedHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadStability
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory read by the published term and DFS heads

The address formulas use four scalar words of the old level, its table
heads and the block pitch. The selected shrinking layout needs one more
read from the score table. Each of these cells is outside the fields
published at offsets 36 through 53.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockHeadStability

open BurstRAM BurstRAM.PrivateRAM DescriptorSpace PhaseRecipe LevelFields Compression SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {pub : Fin 5 → Word w} {state : Word w} {original mem : Memory w}
variable {L : Layout} {first : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (recordsEnd)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (firstRecord)

variable (i : Fin S.steps)

abbrev F := BlockProgram.geometry B
abbrev origin := BlockProgram.arena B i.val 0
abbrev chosen := ShrinkBlockInputs.selectedInputs B (F B) i (origin B i)
abbrev a := ShrinkBlockInputs.a i

/-- RHS expressions at offsets 36 through 39 on a shrinking substep. -/
def shrinkTerms : Fin 4 → Expr :=
  ![(chosen B i).termBase,.lit (chosen B i).termStride,SelectedPlan.layout (chosen B i),
    ShrinkBundlePlan.absoluteCD i.val (a i) (origin B i)]

/-- RHS expressions at offsets 36 through 39 on the degree refresh. -/
def refreshTerms : Fin 4 → Expr :=
  let s := RefreshBlockPlan.shape B
  let p := RefreshBlockPlan.input (F B) S.steps (0 : Fin 6)
  ![PortRefresh.LevelRecipe.termStart s p,.lit s.stride,.lit 0,.lit 0]

end CompressorRecords.BlockHeadStability

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorHeaderOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Planner reads for the initial and substep header visits

The first-header formula reads the row count. Level offsets read the pitch.
Only the cursor planner loads additional words, namely its six scalar inputs
in the permanent first-level frame. These facts apply to each reference
memory at which the corresponding visit is prepared.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.HeaderOperands

open BurstRAM PhaseRecipe BlockPlanner BlockHeaderRun DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ} (D : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)

/-- The start, stop, and parameter expressions of a visit read only addresses allowed by the
specified region. -/
structure Supported (v : Visit) : Prop where
  initial : v.initial.ReadsFrom D pub s m
  stop : v.stop.ReadsFrom D pub s m
  params : ∀ j, (v.params j).ReadsFrom D pub s m

end CompressorRecords.HeaderOperands

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWindowPrepared
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing script-window packets from their source operands

During online planning the recipe sees the same persistent data and
level stride as the physical source computation. Its block-header state
is determined by the actual calendar ordinal. Structural read footprints
therefore suffice to replay each operand formula and to obtain the typed
worker launch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule BlockPlanner DescriptorSpace SourceTransport PhaseRecipe
open scoped Fin.CommRing

namespace BlockPlanner.Window

variable {w : ℕ} {A : Script} {visits : List BlockPlanner.Visit} (W : Window A visits)
variable (L : Layout) (base : Word w)
local notation "pt" => Workspace.ports (arity A.catalog) base

/-- The recipe may read the immutable pitch and row total in addition to
the data suffix. The tag, active frame and current row are excluded. -/
def operandRegion (A : Script) (L : Layout) (base : Word w) (x : ℕ) :=
  x = (Workspace.ports (arity A.catalog) base).rows.val ∨ x = ((Workspace.ports (arity A.catalog) base).directory - 1).val ∨ levelStart L 0 ≤ x

/-- Source operand evidence. The state here is the first level of the
specified block, rather than the header of the local substep. -/
structure Evaluated (i : Fin visits.length) (t : ℕ) (ref : Memory w) (v : SourceOnline.Visit A w) : Prop where
  index : v.phase = W.index i
  start : (A.visit v.phase).initial.eval (pt).data (levelStart L (A.levelsPerBlock*t) : Word w) ref = v.start
  stop : (A.visit v.phase).stop.eval (pt).data (levelStart L (A.levelsPerBlock*t) : Word w) ref = v.stop
  params : ∀ j, ((A.visit v.phase).params j).eval (pt).data (levelStart L (A.levelsPerBlock*t) : Word w) ref = v.params j
  startReads : (A.visit v.phase).initial.ReadsFrom (operandRegion A L base) (pt).data
    (levelStart L (A.levelsPerBlock*t) : Word w) ref
  stopReads : (A.visit v.phase).stop.ReadsFrom (operandRegion A L base) (pt).data
    (levelStart L (A.levelsPerBlock*t) : Word w) ref
  paramReads : ∀ j, ((A.visit v.phase).params j).ReadsFrom (operandRegion A L base) (pt).data
    (levelStart L (A.levelsPerBlock*t) : Word w) ref

end BlockPlanner.Window
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceGroups
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joining contiguous groups of online descriptor packets

Each group retains the actual execution on the raw memory, the event footprint and
clock bounds, and the recipe evaluation at the packet's live ordinal. Groups are
joined at the exact post-memory of their predecessors, shifting the ordinal by the
number of preceding visits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM BlockPlanner DescriptorSpace

variable {w : ℕ}

/-- Memory after replaying the reports from a list of online visit packets in order. -/
def post {A : Script} (m : Memory w) (ps : List (Packet A w)) := after m (eventLog (ps.flatMap SourceWalk.Packet.reports))

/-- Chronological packets whose runs satisfy the clock and memory bounds and whose recipes
match successive live ordinals. -/
structure Group (A : Script) (L : Layout) (base : Word w) (cap ordinal total : ℕ)
    (raw : Memory w) (ps : List (Packet A w)) : Prop where
  chronological : SourceWalk.Chronological Visit.Runs raw ps
  checked : ∀ p ∈ ps, Checked A L cap p
  prepared : ∀ i : Fin ps.length, Prepared A L base (ordinal+i.val) total ps[i.val]

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWindowPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checked chronological packets of an installed block window

Each stage runs with its own actual input memory. Source writes lie above
the controller words, so the row count and pitch stay valid throughout the
window. The native online launcher reads the same operands at the stage's
actual repeated-block ordinal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner.Window

open BurstRAM Schedule DescriptorSpace PhaseRecipe SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {A : Script} {visits : List BlockPlanner.Visit} (W : Window A visits)
variable (L : Layout) (base : Word w) (t : ℕ)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "pub" => Schedule.Ports.data pt
local notation "st" => (levelStart L (A.levelsPerBlock*t) : Word w)
local notation "D" => operandRegion A L base

/-- A visit has a run within the instruction bound and its operand expressions read only the
specified data region. -/
def Raw (bound : ℕ) (v : BlockPlanner.Visit) (m : Memory w) (rs : List (Report w)) :=
  ∃ fuel bits, fuel ≤ bound ∧ HeaderPacket.Run L pub st v m rs fuel bits ∧ HeaderOperands.Supported D pub st m v

end CompressorRecords.BlockPlanner.Window

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPublishedHeadWindows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing consecutive header writes at their block ordinals

The emitted source reports determine both the frame at every intermediate
visit and the physical branch tapes. The global fixed catalog supplies a
uniform clock for the six-instruction publishers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe SourceTransport Schedule
open scoped Fin.CommRing


variable {w N : ℕ}

/-- Reports writing consecutive fields from the supplied base, with each right-hand side
evaluated in the entry memory. -/
def fieldReports (base : ℕ) (pub : Fin 5 → Word w) (st : Word w) (m : Memory w) (rhs : Fin N → Expr) :=
  List.ofFn fun j ↦ report ((base+j.val : ℕ) : Word w) ((rhs j).eval pub st m)

variable {k : Type*} [_root_.Field k] {S : Compression.BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t step offset : ℕ) (rhs : Fin N → Expr)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock prog * t
local notation "st" => (levelStart L (first) : Word w)
local notation "head" => levelStart L (first+step)
local notation "stages" => fieldVisits step offset rhs
local notation "Pkt" => SourceWalk.Packet (SourceOnline.Visit prog w) w

/-- The exact source image and its verified occurrence in the fixed online
program. All packets have the ordinal at which their planner will run. -/
structure Installed (W : Window prog stages) (cap : ℕ) (m : Memory w) : Prop where
  source : Published L pub st m (head+offset) (fun j ↦ LevelFields.address step (offset+j.val)) rhs
  online : ∃ ps : List Pkt, SourceOnline.Group prog L base cap ((prog).initial.length+t*(prog).block.length+W.before.length) (directoryRows L) m ps ∧
    ps.map (fun p ↦ p.stage.phase) = W.indices ∧
    ps.flatMap SourceWalk.Packet.reports = fieldReports (head+offset) pub st m rhs ∧
    ps.flatMap (fun p ↦ p.stage.choices) = List.replicate N []

end CompressorRecords.PublishedHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadWindows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four DFS publication windows of a compression block

A shrinking block publishes four term operands and fourteen addresses.
The refresh publishes four term operands and the next level address.
Every group runs at its occurrence in the global online script.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace PhaseRecipe BlockPlanner Schedule SourceTransport Compression
open scoped Fin.CommRing

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t cap : ℕ) (m : Memory w)

variable {B base positions blocks t cap m}

variable (B) (i : Fin S.steps)

/-- The fourteen address expressions published for the selected shrinking reader, computed from
the four designated scratch tables. -/
def dataValues : Fin 14 → Expr := BlockDataHeads.values B (BlockProgram.geometry B) i
  (BlockProgram.arena B i.val 0) (BlockProgram.arena B i.val 1) (BlockProgram.arena B i.val 2) (BlockProgram.arena B i.val 3)

end CompressorRecords.PublishedHeads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyVisitWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Six consecutive native visits that compute the shrinking directory

The tag projection and zero publication precede the color directory. Both
offset visits begin in the post-memory of the color reader. Each packet keeps
its exact native program, public parameters, cursor interval and choice tapes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyVisit

open BurstRAM PrivateRAM Compression BlockPlanner PhaseRecipe Greedy GreedyArena
open scoped Fin.CommRing

variable {w a g z : ℕ} {X : GreedyArena.ShrinkingState a g} {T : IncidenceDirectory w}
  {m : Memory w} (r : GreedyArena.Run X T z m)

/-- Initial cursor for a greedy stage. Record readers start at their first record address and
the other stages start at zero. -/
def start : Stage → Word w
  | .colorRead => (L r).base 0
  | .tagRead => (K r).base 0
  | _ => 0

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPlannerFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reads of the six greedy launch recipes

The recipes use the pitch word, three scalar fields, three old incidence
heads, and the selected table head. The locations are computed relative to
the first level of the block at the actual visit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyVisit

open BurstRAM PhaseRecipe BlockPlanner DescriptorSpace Greedy
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (firstRecord)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (recordsEnd)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (controls)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (prepare)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (read)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (projectionParams)

variable {w : ℕ}

/-- When the launch state addresses the correct block, each loaded scalar
is in the data region, and the sole address load below it is the pitch. -/
theorem scalar_support (D : ℕ → Prop) {pub : Fin 5 → Word w} {s : Word w} {mem : Memory w}
    (L : Layout) (first step offset : ℕ) (entry : LevelFields.Entry L first pub s mem)
    (pitch : D (pub 1-1).val) (allowed : D (levelStart L (first+step)+offset))
    (fit : levelStart L (first+step)+offset < 2^w) :
    (LevelFields.scalar step offset).ReadsFrom D pub s mem := by
  refine ⟨⟨⟨trivial,trivial,⟨trivial,trivial⟩,pitch⟩,trivial⟩,?_⟩
  rw [LevelFields.eval_address entry,Fin.val_natCast,Nat.mod_eq_of_lt fit]
  exact allowed

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory reads of the fixed AB launch recipes

The row-indexed workers derive their public words from four level scalars,
the first scratch-table head and the AB-bank head. Each prologue parameter
is an affine base, a stride, or the zero bias.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM PhaseRecipe BlockPlanner
variable {w : ℕ} (D : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (mem : Memory w)
local notation "reads" => Expr.ReadsFrom D pub s mem

/-- Evaluating the AB recipe's row count, four input column heads, two strides and bank origin
reads only the allowed memory region. -/
structure Supported (I : Inputs) : Prop where
  rows : reads I.rows
  oldStarts : reads I.oldStarts
  oldWidths : reads I.oldWidths
  oldStride : reads I.oldStride
  newStarts : reads I.newStarts
  newWidths : reads I.newWidths
  newStride : reads I.newStride
  firstBank : reads I.firstBank

end CompressorRecords.ShrinkABSliceRecipe

namespace CompressorRecords.BlockSlices

open BurstRAM PhaseRecipe BlockPlanner Compression ShrinkBlockInputs ShrinkBundlePlan
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (firstRecord)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (recordsEnd)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (i : Fin S.steps) {w : ℕ}
variable (D : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (mem : Memory w)
local notation "reads" => Expr.ReadsFrom D pub s mem

/-- Exact block operands need four scalar and two table-pointer reads. -/
theorem ab_supported (origin abArena : Expr) (header : ∀ j : Fin 4, reads (LevelFields.scalar i.val j.val))
    (base : reads origin) (arena : reads abArena) :
    ShrinkABSliceRecipe.Supported D pub s mem (abInputs i origin abArena) := by
  have vert : reads (LevelFields.vertices i.val) := header 0
  have degree : reads (LevelFields.degree i.val) := header 1
  have lanes : reads (LevelFields.lanes i.val) := header 2
  have residual : reads (LevelFields.residualLanes i.val) := header 3
  have ending (width : ℕ) (x : Expr) (hx : reads x) : reads (recordsEnd i.val width x) := ⟨⟨hx,vert⟩,vert,trivial⟩
  have off : reads (GreedyLevelPlan.offsetBase i.val (a i) origin) := ending _ _ base
  have sh : reads (GreedyLevelPlan.shiftBase i.val (a i) origin) := ending _ _ off
  have pre : reads (preliminary i.val (a i) origin) := ⟨⟨sh,vert,degree⟩,trivial⟩
  have sites : reads (LevelFields.sites i.val) := ⟨vert,lanes⟩
  have slots : reads (LevelFields.slots i.val) := ⟨sites,degree⟩
  have own : reads (owner i.val (a i) origin) := ⟨pre,trivial,sites⟩
  have c : reads (counts i.val (a i) origin) := ⟨own,trivial,slots⟩
  have b : reads (bundles i.val (a i)) := ⟨⟨vert,trivial,residual⟩,degree⟩
  have bc : reads (bucketCount i.val (a i)) := ⟨trivial,b⟩
  have id : reads (ids i.val (a i) origin) := ⟨c,bc⟩
  have rect : reads (rectangle i.val (a i)) := ⟨bc,trivial⟩
  have rank : reads (ranks i.val (a i) origin) := ⟨⟨id,rect⟩,rect⟩
  have so : reads (sorted i.val (a i) origin) := ⟨rank,slots⟩
  have block : reads (blockSize i.val (a i)) := ⟨b,trivial⟩
  have ps : reads (prefixStart i.val (a i) origin) := ⟨so,trivial,block⟩
  have tot : reads (totalStart i.val (a i) origin) := ⟨ps,trivial,block⟩
  have ab : reads (abStart i.val (a i) origin) := ⟨tot,bc⟩
  exact ⟨b,ps,so,trivial,⟨ab,block⟩,ab,trivial,arena⟩

end CompressorRecords.BlockSlices

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHeaderReads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Published level fields read by the shrinking calendar recipes

The old site, degree and residual-lane counts, the six incidence heads
and the first scratch pointer are read from the actual level header.
Agreement on the shared data region transports these values through the
scheduler's launch.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHeaderReads

open BurstRAM BlockPlanner Compression DescriptorSpace ShrinkBlockInputs SourceTransport
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (L : Layout) (first : ℕ)

local notation "here" => levelStart L (first+i.val)

/-- Only the fields actually used by the term planner are specified. -/
structure Header (mem : Memory w) : Prop where
  room : here+60 < 2^w
  vertices : mem (here+0) = (Fintype.card X.Base : Word w)
  degree : mem (here+1) = ((2^(a i) : ℕ) : Word w)
  lanes : mem (here+2) = ((2^(packingLaneBits (a i) g) : ℕ) : Word w)
  residual : mem (here+3) = ((2^g : ℕ) : Word w)
  incidence : ∀ c : Fin 6, mem (here+(54+c.val)) = T.column c
  scratch : mem (here+60) = (start : Word w)

variable {i X T start L first}

theorem Header.reads {pub : Fin 5 → Word w} {state : Word w} {mem : Memory w}
    (h : Header i X T start L first mem) (entry : LevelFields.Entry L first pub state mem) :
    ShrinkBundlePlan.Reads X (BlockProgram.geometry B) i.val (BlockProgram.arena B i.val 0) pub state mem start T := by
  have cell (offset : ℕ) (hoff : offset ≤ 60) :
      (LevelFields.scalar i.val offset).eval pub state mem = mem (here+offset) :=
    LevelFields.eval_scalar entry i.val offset ((Nat.add_le_add_left hoff _).trans_lt h.room)
  refine ⟨⟨(cell 0 (by decide)).trans h.vertices,(cell 1 (by decide)).trans h.degree,
    (cell 3 (by decide)).trans h.residual,fun c => ?_,(cell 60 le_rfl).trans h.scratch⟩,
    (cell 2 (by decide)).trans h.lanes⟩
  exact (cell (54+c.val) (by have := c.isLt; omega)).trans (h.incidence c)

end CompressorRecords.ShrinkHeaderReads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Score operands in the actual shrinking block header -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScorePackets

open BurstRAM Compression BlockPlanner ShrinkBlockInputs DescriptorSpace PhaseRecipe
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "O" => BlockProgram.arena B i.val 0
local notation "I" => selectedInputs B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0)

variable (pub : Fin 5 → Word w) (st : Word w) (mem : Memory w)

theorem term_support {L : Layout} {first : ℕ} (h : ShrinkHeaderReads.Header i X T start L first mem)
    (entry : LevelFields.Entry L first pub st mem) (D : ℕ → Prop) (pitch : D (pub 1-1).val)
    (cells : ∀ n ≤ 60, D (levelStart L (first+i.val)+n)) :
    (I).motifs.ReadsFrom D pub st mem ∧ (I).termBase.ReadsFrom D pub st mem := by
  have field (n : ℕ) (hn : n ≤ 60) : (LevelFields.scalar i.val n).ReadsFrom D pub st mem :=
    GreedyVisit.scalar_support D L first i.val n entry pitch (cells n hn) ((Nat.add_le_add_left hn _).trans_lt h.room)
  have base : (O).ReadsFrom D pub st mem := field 60 le_rfl
  have inputs := BlockSlices.ab_supported i D pub st mem O O
    (fun j => field j.val (by have := j.isLt; omega)) base base
  have count : (I).motifs.ReadsFrom D pub st mem := ⟨inputs.rows,trivial⟩
  exact ⟨count,⟨⟨inputs.newWidths,trivial,count⟩,trivial,count⟩⟩

end CompressorRecords.ScorePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadSequence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Chronological DFS head publications on the allocated graph levels

The second publication starts from the first group's actual output. The
joined source group records every global ordinal and every emitted report.
For shrinking levels the original graph header and table capacity locate
the selected-layout bit beyond the published scalar fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe Schedule Compression
open scoped Fin.CommRing

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t step cap : ℕ) (m : Memory w)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock prog * t
local notation "st" => (levelStart L (first) : Word w)
local notation "here" => levelStart L (first+step)

variable {N : ℕ} (terms : Fin 4 → Expr) (heads : Fin N → Expr)
    (W : Window (BlockProgram.script B) (fieldVisits step 36 terms))
    (V : Window (BlockProgram.script B) (fieldVisits step 40 heads))
local notation "mid" => image pub st m (here+36) terms

/-- The two physical publication groups, with the second attached to the
first's exact final memory and immediately succeeding ordinal. -/
structure Pair : Prop where
  termGroup : Installed (N:=4) B base positions blocks t step 36 terms W cap m
  dataGroup : Installed (N:=N) B base positions blocks t step 40 heads V cap mid
  consecutive : V.before.length = W.before.length+4

end CompressorRecords.PublishedHeads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadataWindows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing the DFS metadata in shrinking and refresh substeps -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockMetadata

open BurstRAM Compression DescriptorSpace BlockPlanner Schedule SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w : ℕ} (base : Word w) (positions blocks t cap : ℕ) (m : Memory w)

/-- Header fields published by the shrinking pass at this scheduled degree. -/
def shrinkFields (i : Fin S.steps) : Fields := .shrink (ShrinkBlockInputs.a i)
  (ShrinkBlockInputs.selectedInputs B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0))

/-- Header fields published when the port refresh reaches its metadata stage. -/
def refreshFields : Fields := .refresh S.steps (BlockProgram.arena B S.steps 4)

end CompressorRecords.BlockMetadata

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCopyIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copying the six incidence columns into the next level

The worker copies one external word per call. Each column starts at cursor zero
and stops after its populated rows. The three base columns therefore copy only
base ports, even when the actual columns have many more lane positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CopyIncidence

open BurstRAM BurstRAM.PrivateRAM Compression PrimedStackRAM PhaseRecipe
open scoped Fin.CommRing

variable {w a l : ℕ}

theorem row_spec (src dst : Word w) (j : ℕ) (m : Memory w) :
    let r := row src dst j m
    execute (program src dst) 12 ((program src dst).start (j : Word w)) m [] = some r ∧
    r.result = some ((j+1 : ℕ) : Word w) ∧
    after m r.events = writeMemory m (dst+(j : Word w)) (m (cell src j)) ∧
    r.events.length = 11 ∧ r.probes = 2 ∧ choiceBits r.events = [] := by
  obtain ⟨es,he,hm,hlen,hprobes,hchoices⟩ :=
    LiveAuxiliaryHeaders.copyWord_native (copyPublic src dst) (j : Word w) m
  change execute (program src dst) 12 ((program src dst).start (j : Word w)) m [] = _ at he
  have hrow : row src dst j m = ⟨es,some ((j : Word w)+1)⟩ := by
    unfold row
    rw [he]
    rfl
  dsimp only
  rw [hrow]
  refine ⟨he,by simp,?_,hlen,hprobes,hchoices⟩
  simpa [copyPublic,cell] using hm

/-- Twelve units of private fuel suffice. Each call has eleven events,
two probes and no branch choices. Its charge includes one unit for the call. -/
theorem scan_native (src dst : Word w) (k n : ℕ) (m : Memory w) :
    let P := (copyPass.table.instantiate w (copyPublic src dst)).program
    let rs := scan src dst k n m
    runSegment P 12 (some (k : Word w)) m (List.replicate n []) = some rs ∧
    endState (some (k : Word w)) rs = some ((k+n : ℕ) : Word w) ∧
    rs.length = n ∧ (∀ r ∈ rs, r.events.length = 11 ∧ r.probes = 2 ∧ choiceBits r.events = []) ∧
    RAMBuckets.cost Report.probes rs = 3*n := by
  induction n generalizing k m with
  | zero => exact ⟨rfl,rfl,rfl,by simp [scan],rfl⟩
  | succ n ih =>
    let r := row src dst k m
    obtain ⟨he,hs,_,work⟩ := row_spec src dst k m
    obtain ⟨hr,hend,hl,hw,hc⟩ := ih (k+1) (after m r.events)
    dsimp only
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [List.replicate_succ,runSegment,he]
      change (runSegment (program src dst) 12 r.result _ _).map (r :: ·) = _
      rw [show r.result = _ from hs,hr]; rfl
    · change endState r.result _ = _
      rw [hs,hend,show k+1+n = k+(n+1) by omega]
    · exact congrArg Nat.succ hl
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact work
      · exact hw _ h
    · change 1+r.probes+RAMBuckets.cost _ _ = _
      rw [hc,show r.probes = 2 from work.2.1]; omega

/-- Only live cells of the six arrays participate in the separation hypotheses.
The source may lie on either side of any destination column. -/
structure Regions (X : State a l) (T U : IncidenceDirectory w) : Prop where
  fits : ∀ c, rows X c ≤ 2^w
  source : ∀ c d i j, i < rows X c → j < rows X d → cell (T.column c) i ≠ cell (U.column d) j
  destination : ∀ c d i j, c ≠ d → i < rows X c → j < rows X d →
    cell (U.column c) i ≠ cell (U.column d) j

variable (X : State a l) (T U : IncidenceDirectory w)

/-- The complete copy scan for one incidence column between the source and destination level
directories. -/
def columnScan (c : Fin 6) (m : Memory w) :=
  scan (T.column c) (U.column c) 0 (rows X c) m

/-- Execute each column in sequence, feeding its actual final memory to
the next worker. Each column has a fresh zero cursor and public operands. -/
def reports : List (Fin 6) → Memory w → List (Report w)
  | [], _ => []
  | c :: cs, m =>
    let rs := columnScan X T U c m
    rs ++ reports cs (after m (eventLog rs))

/-- Each worker call sequence runs with its own two column heads. -/
inductive Runs : List (Fin 6) → Memory w → List (Report w) → Prop
  | nil (m) : Runs [] m []
  | cons (c : Fin 6) {cs m rs more}
      (native : runSegment (program (T.column c) (U.column c)) 12 (some 0) m
        (List.replicate (rows X c) []) = some rs)
      (next : Runs cs (after m (eventLog rs)) more) : Runs (c::cs) m (rs++more)

theorem reports_run (cs : List (Fin 6)) (m : Memory w) :
    Runs X T U cs m (reports X T U cs m) := by
  induction cs generalizing m with
  | nil => exact .nil m
  | cons c cs ih =>
    exact .cons c (scan_native (T.column c) (U.column c) 0 (rows X c) m).1 (ih _)

end CompressorRecords.CopyIncidence

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedTailPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four chronological placement, role and child-directory packets -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedTailPackets

open BurstRAM Compression BlockPlanner PhaseRecipe SourceTransport DescriptorSpace SelectedArena
open ShrinkHistoryTrace
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (I : SelectedPlan.Inputs) (X : State a (packingLaneBits a g))
  (term : Word w) (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w)

/-- Requires the size, term, old outgoing-incidence, and preliminary operand expressions used
by the four tail visits to read only addresses in `D`. -/
structure Footprint (D : ℕ → Prop) (pub : Fin 5 → Word w) (st : Word w) (m : Memory w) : Prop where
  sites : I.oldSites.ReadsFrom D pub st m
  newSites : I.newSites.ReadsFrom D pub st m
  slots : I.oldSlots.ReadsFrom D pub st m
  motifs : I.motifs.ReadsFrom D pub st m
  term : I.termBase.ReadsFrom D pub st m
  oldOut : I.oldActualOut.ReadsFrom D pub st m
  prior : ∀ j, (I.preliminary j).ReadsFrom D pub st m

end CompressorRecords.SelectedTailPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshLevelDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected refresh's immediate-preimage directory

The binary port coordinates become part of the new base without changing
the ordinal of a position. Consequently the physical singleton rows
produced by the refresh placement worker are exactly the preimages of the
chosen mathematical term in both states' stored orders.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshPlacement

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PairSimulation.LocalHistory
open PairSimulation.TraversalRows
open scoped Classical
set_option maxHeartbeats 1500000

variable {w g : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {A : Type*} [CommRing A] (f : B.Entry → A) (hf : B.IsSolution f)
variable (X : State S.portExponent (S.portExponent+g))

local notation "a" => S.portExponent

local notation "p" => actualPass f hf X

variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh)

/-- A refresh placement preserves the machine's physical identifier exactly,
including the high-order promoted port and low-order residual lane fields. -/
theorem placement_identity : RepresentsPlacement (w := w) (siteOrder X) (siteOrder ((p).next c))
    ((p).step.term c).place id := by
  rintro ⟨base,lane⟩
  unfold siteWord
  apply congrArg (Fin.ofNat (2^w))
  change (bitWordFinEquiv (a+g) lane).val + 2^(a+g) * (X.baseIndex base).val =
    (bitWordFinEquiv g ((splitBitWord a g lane).2)).val + 2^g *
      ((bitWordFinEquiv a ((splitBitWord a g lane).1)).val + 2^a*(X.baseIndex base).val)
  rw [splitBitWord_number,pow_add]
  ring

end CompressorRecords.RefreshPlacement

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLogAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Read and write bounds for native report lists

The bounds compose when report lists are concatenated. A scan that writes
one cell at each ordinal accesses exactly its addressed column.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM SourceTransport
open scoped Fin.CommRing

variable {w : ℕ}

/-- Bounds on every address actually read or written, including repeated
writes to cells whose eventual values agree with the input. -/
abbrev LogAccess (rd wr : ℕ → Prop) (rs : List (Report w)) :=
  Reads rd (eventLog rs) ∧ Writes wr (eventLog rs)

theorem LogAccess.append {rd wr : ℕ → Prop} {rs ts : List (Report w)}
    (r : LogAccess rd wr rs) (t : LogAccess rd wr ts) : LogAccess rd wr (rs++ts) := by
  simp only [LogAccess,eventLog,List.flatMap_append]
  exact ⟨fun a v ha ↦ (List.mem_append.mp ha).elim (r.1 a v) (t.1 a v),
    fun a v ha ↦ (List.mem_append.mp ha).elim (r.2 a v) (t.2 a v)⟩

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected refresh placement packet

The fourth refresh window fills three consecutive arrays in table four.
The old scalar header gives the number of sites and its native table-head
bank gives the base. The output identifies the singleton preimages of the
selected term and retains the headers and controller words.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshPlacement

open BurstRAM BlockPlanner Compression Compression.DegreeRefresh
open DescriptorSpace PhaseRecipe Schedule SourceTransport SourceOnline
open PairSimulation.TraversalRows
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : Word w) (positions blocks t : ℕ)

variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable (X : State S.portExponent (S.portExponent + g))
variable (c : Compression.Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

/-- The chosen pass with its actual promoted port order and branch selector. -/
abbrev selectedLevel : SelectedLevel B f hf :=
  ⟨_, _, _, _, X, _, PassOrigin.refresh (B := B) (f := f) (hf := hf) X, c, sel⟩

end CompressorRecords.RefreshPlacement

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceProgress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local progress of the transposed AB scans

A bundle can be visited at a fixed count, interval or incidence ordinal
after any number of calls on other bundles. Its input fields and its own bank
suffice to continue the three stages from their verified prefixes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IndexedStarts

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SliceRAM SliceSchedule

variable {w : ℕ}

/-- The old- and new-endpoint directories index the first `k` intersection frames, grouping
them by the old and new field ordinals respectively. -/
structure Dirs (B : Word w) (old new : List ℕ) (k : ℕ) (mem : Memory w) : Prop where
  oldRows : (oldBank (adj B old.length new.length)).Represents mem
    (fun j => (sliceAt old new j).length) (· / new.length) k
  newRows : (newBank (adj B old.length new.length)).Represents mem
    (fun j => (sliceAt old new j).length) (· % new.length) k

end CompressorRecords.IndexedStarts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External accesses in the shrinking slot preparation and column copies

Every preparation call has one external write and no reads. Each copy call
reads one live source cell and writes the corresponding destination cell.
The resulting bounds apply to every individual source segment of the
twenty-two-visit program when the directory and output scans have their
respective event bounds.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords (addr_val)

variable {w : ℕ}

namespace CopyIncidence

open Compression

/-- Natural half-open intervals of the six live columns. -/
def ColumnCell {a l : ℕ} (Y : State a l) (T : IncidenceDirectory w) (x : ℕ) : Prop :=
  ∃ c, (T.column c).val ≤ x ∧ x < (T.column c).val+rows Y c

theorem copy_events_native (src dst i : Word w) (m : Memory w) :
    let M := (copyPass.table.instantiate w (copyPublic src dst)).program
    execute M 12 (M.start i) m [] = some ⟨copyEvents src dst i m,some (i+1)⟩ := by
  change execute ((template LiveAuxiliaryHeaders.copyWord 7).instantiate w (copyPublic src dst)).program
    (1+LiveAuxiliaryHeaders.copyWord.length) ⟨_,i,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template,run_eq_trace]
  simp (config := {decide := true}) [LiveAuxiliaryHeaders.copyWord,trace,Op.effect,Function.update,copyPublic,
    copyEvents,BinaryOp.eval]

/-- Every copied report reads the selected source column at its own ordinal
and writes only the same ordinal in the corresponding destination column. -/
theorem Runs.footprint {a l : ℕ} {Y : State a l} {T U : IncidenceDirectory w} {cs : List (Fin 6)}
    {m : Memory w} {rs : List (Report w)} (run : Runs Y T U cs m rs)
    (roomT : ∀ c, (T.column c).val+rows Y c ≤ 2^w) (roomU : ∀ c, (U.column c).val+rows Y c ≤ 2^w) :
    LogAccess (ColumnCell Y T) (ColumnCell Y U) rs := by
  induction run with
  | nil => exact ⟨fun _ _ h ↦ (List.not_mem_nil h).elim,fun _ _ h ↦ (List.not_mem_nil h).elim⟩
  | cons c hr _ ih =>
    refine LogAccess.append ?_ ih
    let src := T.column c
    let dst := U.column c
    let ev := fun m i ↦ copyEvents src dst i m
    refine (StageFrame.scan _ 12 0 (rows Y c) (fun _ _ ↦ True) ev _ _
      (fun _ _ _ m ↦ copy_events_native src dst _ m) ?_ (Nat.zero_le _) _ _
      trivial (by simpa only [Nat.sub_zero,Nat.cast_zero] using hr)).2.2
    intro j _ hj _ _
    have addr (D : IncidenceDirectory w) (room : (D.column c).val+rows Y c ≤ 2^w) :
        ColumnCell Y D (D.column c+(j : Word w)).val := by
      refine ⟨c,?_⟩
      rw [column_val _ _ (by omega)]
      omega
    refine ⟨trivial,?_,?_⟩
    · intro x v hx; simp [ev,copyEvents] at hx
      exact hx.1 ▸ addr T (roomT c)
    · intro x v hx; simp [ev,copyEvents] at hx
      exact hx.1 ▸ addr U (roomU c)

end CopyIncidence

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkABFrameAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical pointers for the AB operand copies

The resident map supplies its dense motif ordinal. Dividing this by the
number of AB pieces selects a thick-wire list, in the order actually written
by the preimage scan. Its old arc ID locates the independent child half. The
rank at that same ID selects the source-major slice frame in the bundle bank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkAB.Physical

open Compression Compression.PackingData CompressorRecords CompressorRecords.PhaseRecipe
open BurstRAM BurstRAM.PrivateRAM BundleLists ShrinkSliceArrays
open scoped Fin.CommRing

variable {w a g : ℕ} (X : State a (packingLaneBits a g))
local notation "P" => X.packingData
local notation "d" => 2 ^ a
local notation "c" => Shrink.colors a
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "pieces" => pieceCount d c

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkAB.Physical.instDecidableEqBase
variable (h : Header) (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable (q : Fin 6 → Word w) (s : Fin 5 → Word w) (first dest : ℕ)

/-- Agreement of the evaluated AB header with the selected motif ordinal, classified lists,
rank array, frame bank, and private destination. -/
structure Header.Stored (m : (P).Motif) : Prop where
  motif : (h.motif.eval pub state mem).val = (ShrinkMotifOrder.stateNumber X m).val
  lists : h.lists.eval pub state mem = q 5
  listStride : h.listStride.eval pub state mem = q 4
  rankBase : h.rankBase.eval pub state mem = s 1
  banks : h.banks.eval pub state mem = CursorRAM.encode w first
  destination : h.destination.eval pub state mem = CursorRAM.encode w dest

variable {q s first dest}
variable (m : X.packingData.Motif) (stored : h.Stored X pub state mem q s first dest m)
variable (arcFit : Fintype.card X.Base * 2 ^ (packingLaneBits a g) * 2 ^ a ≤ 2 ^ w)
variable (bucketFit : (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a +
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a ≤ 2 ^ w)
variable (pieceFit : pieceCount (2 ^ a) (Shrink.colors a) < 2 ^ w)
local notation "b" => X.packingData.bundle m
local notation "port" => portIndex sites b
local notation "fiber" => Subtype.mk m (Eq.refl b)
local notation "piece" => X.shrinkNumber b fiber

include stored pieceFit in
theorem coordinates :
    (h.bundle pieces).eval pub state mem = CursorRAM.encode w (port).val ∧
      (h.piece pieces).eval pub state mem = CursorRAM.encode w (piece).val := by
  have dy : (CursorRAM.encode w pieces).val = pieces := Nat.mod_eq_of_lt pieceFit
  have hm := stored.motif.trans (ShrinkMotifOrder.number_val (P) X.shrinkNumber sites m)
  have v := unpack (x := h.motif.eval pub state mem) (y := CursorRAM.encode w pieces)
    (u := (port).val) (v := (piece).val) (by rw [dy]; exact hm)
    (by rw [dy]; exact (piece).isLt)
  exact ⟨of_val v.1, of_val v.2⟩

open _root_.OAI.Computability.VPVNP.CompressorRecords (row_fits)

end PairSimulation.ShrinkAB.Physical

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCDFieldAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct pointers to the two unsplit CD operands

The motif's rank is relative to its bundle. Its classified row contains old
arc IDs in append order. A fixed-size rank comparison retrieves the matching
original ID. The thickness column at its source chooses which of the two
private child halves belongs to C and which belongs to D.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCD

open Compression Compression.PackingData CompressorRecords CompressorRecords.PhaseRecipe
open BurstRAM BurstRAM.PrivateRAM BundleLists
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkCD.instDecidableEqBase
variable (H : Header) (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable {q : Fin 6 → Word w} {s : Fin 5 → Word w} {first dest : ℕ}
variable (m : X.packingData.Motif) (stored : H.fields.Stored X pub state mem q s first dest m)
variable (arcFit : Fintype.card X.Base * 2 ^ (packingLaneBits a g) * 2 ^ a ≤ 2 ^ w)
variable (bucketFit : (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a +
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a ≤ 2 ^ w)
variable (pieceFit : pieceCount (2 ^ a) (Shrink.colors a) < 2 ^ w)
variable (twoFits : 2 < 2 ^ w)
variable (owners : H.owners.eval pub state mem = q 2)
variable (reg : RowRegions q) (nrows : (q 2).val =
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a +
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a)
variable (cap : pieceCount (2 ^ a) (Shrink.colors a) ≤ (q 4).val)

open _root_.OAI.Computability.VPVNP.CompressorRecords (row_fits)


namespace Published

variable (old motif arenaBase arenaStride destination : Expr)
local notation "hdr" => header a old motif arenaBase arenaStride destination
variable (start : ℕ) (T : IncidenceDirectory w)
local notation "plan" => ShrinkInput.plan X start
local notation "collect" => ShrinkRankSpace.Shape.collectBank plan w

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkCD.instDecidableEqBase
/-- The raw rank, ID and AB bank heads in the old header select the
corresponding ranked input and physical copy setup. -/
theorem abHeader (bankBase target : ℕ)
    (motifWord : (motif.eval pub state mem).val = (ShrinkMotifOrder.stateNumber X m).val)
    (listWord : (load old 46).eval pub state mem = ((plan).ids : Word w))
    (rankWord : (load old 45).eval pub state mem = ((plan).ranks : Word w))
    (banks : (load old 43).eval pub state mem = CursorRAM.encode w bankBase)
    (targetWord : destination.eval pub state mem = CursorRAM.encode w target) :
    let ranks := ShrinkWidthArena.scatterBank T collect ((plan).ranks : Word w)
      (ShrinkInput.widthBase X start)
    (hdr).fields.Stored X pub state mem collect ranks bankBase target m :=
  ⟨motifWord, listWord, rfl, rankWord, banks, targetWord⟩

end Published

end PairSimulation.ShrinkCD

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotCopyLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Address bounds for copying the shrinking incidence directory

The three base columns occupy shorter intervals than the three lane columns.
The destination reserves one full lane column per field. A single interval
comparison therefore suffices to schedule the six canonical copy scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CopyIncidence

open Compression SlotLevel ShrinkSlots BurstRAM

variable {a l w : ℕ} (Y : State a l) (s : SlotLevel.Shape) (h : Heads)

/-- Every live source cell lies between the first base target and the last outgoing width. -/
theorem shrink_column_bounds (baseRows : Fintype.card Y.Base*2^a = baseArcs s)
    (laneRows : Fintype.card Y.Base*2^l*2^a = actualCount s) (scratchRoom : finish s h < 2^w) (c : Fin 6) :
    targetsHead s h ≤ ((directory s h w).column c).val ∧
      ((directory s h w).column c).val + rows Y c ≤ finish s h := by
  let head : Fin 6 → ℕ := ![targetsHead s h, inverseBaseHead s h, shiftsHead s h,
    outHead s h, inHead s h, widthHead s h]
  have b₁ : targetsHead s h + baseArcs s = shiftsHead s h := rfl
  have b₂ : shiftsHead s h + baseArcs s = inverseBaseHead s h := rfl
  have b₃ : inverseBaseHead s h + baseArcs s = outHead s h := rfl
  have b₄ : outHead s h + actualCount s = inHead s h := rfl
  have b₅ : inHead s h + actualCount s = widthHead s h := rfl
  have b₆ : widthHead s h + actualCount s = finish s h := rfl
  have source (c : Fin 6) : targetsHead s h ≤ head c ∧ head c + rows Y c ≤ finish s h := by
    rw [shrink_rows Y s baseRows laneRows]
    fin_cases c
    · change _ ≤ targetsHead s h ∧ targetsHead s h + baseArcs s ≤ _; omega
    · change _ ≤ inverseBaseHead s h ∧ inverseBaseHead s h + baseArcs s ≤ _; omega
    · change _ ≤ shiftsHead s h ∧ shiftsHead s h + baseArcs s ≤ _; omega
    · change _ ≤ outHead s h ∧ outHead s h + actualCount s ≤ _; omega
    · change _ ≤ inHead s h ∧ inHead s h + actualCount s ≤ _; omega
    · change _ ≤ widthHead s h ∧ widthHead s h + actualCount s ≤ _; omega
  have he : (directory s h w).column c = Fin.ofNat _ (head c) := by fin_cases c <;> rfl
  rw [he,Fin.val_ofNat,Nat.mod_eq_of_lt (by have := (source c).2; omega)]
  exact source c

end CompressorRecords.CopyIncidence

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Private fields for absorbed edges in a shrinking pass

Each absorbed edge receives one slot indexed by its dense motif and role
ordinal. The local history scans the restricted list of owners. The source
and target maps at that owner use the same private field.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkHiddenSlots

open BurstRAM CompressorRecords ShrinkHistoryRows Compression LocalHistory
open scoped Classical Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

variable (base stride : ℕ) {e e' : X.packingData.Motif × Fin 4}

section Incidences

open NetworkKernel PackingData ShrinkMotif
open _root_.OAI.Computability.VPVNP.Compression.PackingData (readSupplyEnd)
open _root_.OAI.Computability.VPVNP.Compression.ShrinkMotif (layoutCases_absorbed)

variable {b pad : ℕ} (layout : Bool) (subdiv : Fin 4 → ℕ)
variable (widths : X.packingData.Motif → Bool × Fin 4 → ℕ)
variable {next : Equiv.Perm (X.Base × BitWord (packingTagBits (2 ^ a)))}
variable (I : X.packingData.ShrinkIndex layout subdiv next (2 ^ b) pad) (hpos : ∀ t, 0 < subdiv t)

theorem party_owner (m : X.packingData.Motif) (t : Fin 4) (dir : Bool) :
    X.packingData.shrinkPartySite layout m (party layout t dir) =
      X.packingData.shrinkInternalOwner layout (m,t) := by
  cases dir <;> simp only [shrinkPartySite, party, shrinkInternalOwner, role_src_absorbed, role_dst_absorbed]

end Incidences

end PairSimulation.ShrinkHiddenSlots

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Surviving supply operands in the shrinking kernel

Each surviving wire is gathered from the numbered half-wires of the output
state. At the target this uses the incoming slot of the translated actual
arc. The two endpoints may hold independent half-wire assignments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingOperands

open Compression Compression.PackingData Compression.SurvivingSlots Compression.ShrinkPayload
open LocalHistory NodeArguments

theorem outgoing_list {a g : ℕ} (X : State a g) (u : X.network.Site)
    (z : X.network.Half u) (e : {e // u = X.network.src e}) :
    List.ofFn (fieldBits X u z false ((outgoingOrder X u).entries.symm e)) =
      List.ofFn (z.1 e.val e.property) := by
  obtain ⟨j, rfl⟩ := (outgoingOrder X u).entries.surjective e
  rw [Equiv.symm_apply_apply]
  rfl

theorem incoming_list {a g : ℕ} (X : State a g) (u : X.network.Site)
    (z : X.network.Half u) (e : {e // u = X.network.dst e}) :
    List.ofFn (fieldBits X u z true ((incomingOrder X u).entries.symm e)) =
      List.ofFn (z.2 e.val e.property) := by
  obtain ⟨j, rfl⟩ := (incomingOrder X u).entries.surjective e
  rw [Equiv.symm_apply_apply]
  rfl

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {a b g pad : ℕ} (X : State a (packingLaneBits a g))
variable (layout : Bool) (subdiv : Fin 4 → ℕ)
variable (width : X.packingData.Motif → Fin 4 → ℕ)
variable {next : Equiv.Perm (X.Base × BitWord (packingTagBits (2 ^ a)))}
variable (I : X.packingData.ShrinkIndex layout subdiv next (2 ^ b) pad)
local notation "Y" => X.shrinkOutputState layout subdiv width I
variable (hpos : ∀ t, 0 < subdiv t) (m : X.packingData.Motif) (t : Fin 4)

/-- Packed source or target site of the specified supply edge. -/
noncomputable def site : Bool → (X.Base × BitWord (packingTagBits (2 ^ a))) × BitWord g
  | false => packedSiteEquiv (X.packingData.survivingRole layout (sourceRole layout t) m)
  | true => packedSiteEquiv (X.packingData.survivingRole layout (targetRole layout t) m)

/-- The native slot at the chosen end of one actual subdivision. -/
noncomputable def slot (dir : Bool) (j : Fin (subdiv t)) : Fin (2 ^ b) :=
  let i : Id X.packingData.Motif subdiv := ⟨t, m, j⟩
  let e := X.packingData.shrinkArcEquiv layout subdiv I.outgoing (.inl i)
  let ends := X.packingData.shrinkArc_endpoints layout subdiv I i
  match dir with
  | false => (outgoingOrder (Y) (site X layout m t false)).entries.symm ⟨e, ends.1.symm⟩
  | true => (incomingOrder (Y) (site X layout m t true)).entries.symm ⟨e, ends.2.symm⟩

/-- Word read by the supply map from an arbitrary half-assignment at this endpoint. -/
noncomputable def operand : (dir : Bool) → (Y).network.Half (site X layout m t dir) →
    Fin (width m t) → Bool
  | false => X.packingData.localSurvivingSource layout subdiv width I hpos m t
  | true => X.packingData.localSurvivingTarget layout subdiv width I hpos m t

/-- The physical node field is exactly the corresponding interval of the
local supply operand, at either of its endpoints. -/
theorem slot_bits (dir : Bool) (z : (Y).network.Half (site X layout m t dir)) (j : Fin (subdiv t)) :
    List.ofFn (fieldBits (Y) _ z dir (slot X layout subdiv width I m t dir j)) =
      List.ofFn (sliceWords (width m t) (subdiv t) (hpos t)
        (operand X layout subdiv width I hpos m t dir z) j) := by
  let i : Id X.packingData.Motif subdiv := ⟨t, m, j⟩
  let e := X.packingData.shrinkArcEquiv layout subdiv I.outgoing (.inl i)
  have he := X.packingData.shrinkArc_endpoints layout subdiv I i
  have hw := X.packingData.shrinkSlotWidth_genuine layout subdiv width I.outgoing i
  cases dir with
  | false =>
    change List.ofFn (fieldBits (Y) _ z false
      ((outgoingOrder (Y) _).entries.symm ⟨e, he.1.symm⟩)) = _
    refine (outgoing_list (Y) (site X layout m t false) z ⟨e, he.1.symm⟩).trans ?_
    simp only [operand, localSurvivingSource, Equiv.apply_symm_apply]
    exact ofFn_cast hw (z.1 e he.1.symm)
  | true =>
    change List.ofFn (fieldBits (Y) _ z true
      ((incomingOrder (Y) _).entries.symm ⟨e, he.2.symm⟩)) = _
    refine (incoming_list (Y) (site X layout m t true) z ⟨e, he.2.symm⟩).trans ?_
    simp only [operand, localSurvivingTarget, Equiv.apply_symm_apply]
    exact ofFn_cast hw (z.2 e he.2.symm)

open CompressorRecords CompressorRecords.SliceSchedule ShrinkSurvivingFrames
open scoped Fin.CommRing

section Map

open NetworkKernel ShrinkMotif
open _root_.OAI.Computability.VPVNP.Compression.PackingData (readSupplyEnd)
open _root_.OAI.Computability.VPVNP.Compression.ShrinkMotif (layoutCases)
open _root_.OAI.Computability.VPVNP.Compression.ShrinkMotif (layoutCases_active)

variable (allWidths : X.packingData.Motif → Bool × Fin 4 → ℕ)
local notation "W" => fun m t ↦ allWidths m (layout, t)
local notation "S" => X.shrinkOutputState layout subdiv (W) I

/-- Vertex of the six-party map which owns this end of the surviving wire. -/
def party (layout : Bool) (t : Fin 4) : Bool → Fin 6
  | false => supply.src (layout, t)
  | true => supply.dst (layout, t)

theorem party_site (dir : Bool) :
    X.packingData.shrinkPartySite layout m (party layout t dir) = site X layout m t dir := by
  cases dir <;> simp only [shrinkPartySite, party, role_src_survives, role_dst_survives, site]

/-- Select the incoming or outgoing column of the actual local supply map
at the active edge. Its opposite layout fields use the internal assignment. -/
noncomputable def mapColumn (dir : Bool)
    (h : Placed (X.packingData.shrinkInternalOwner layout) (internalLabel allWidths layout)
      (X.packingData.shrinkPartySite layout m (party layout t dir)))
    (z : (S).network.Half (X.packingData.shrinkPartySite layout m (party layout t dir))) :
    Fin (2 ^ allWidths m (layout, t)) :=
  match dir with
  | false =>
    (X.packingData.shrinkLocalSupplyArg layout subdiv allWidths I hpos m _ h z).1 (layout, t) rfl
  | true =>
    (X.packingData.shrinkLocalSupplyArg layout subdiv allWidths I hpos m _ h z).2 (layout, t) rfl

/-- The reconstructed operand is precisely the bit representation of the
surviving column on independent local half-wires. -/
theorem mapColumn_bits (dir : Bool)
    (h : Placed (X.packingData.shrinkInternalOwner layout) (internalLabel allWidths layout)
      (X.packingData.shrinkPartySite layout m (party layout t dir)))
    (z : (S).network.Half (X.packingData.shrinkPartySite layout m (party layout t dir))) :
    RAMSerialization.wordBits _ (mapColumn X layout subdiv I hpos m t allWidths dir h z) =
      operand X layout subdiv (W) I hpos m t dir
        ⟨fun e he ↦ z.1 e ((party_site X layout m t dir).trans he),
         fun e he ↦ z.2 e ((party_site X layout m t dir).trans he)⟩ := by
  cases dir <;> simp only [mapColumn, shrinkLocalSupplyArg, readSupplyEnd, layoutCases_active,
    Equiv.apply_symm_apply, operand] <;> rfl

end Map

end PairSimulation.ShrinkSurvivingOperands

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingPointers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Runtime pointers for surviving supply slices

The motif ordinal addresses a dense table of original CD arc numbers.
Recover the old base and lane, insert the role and subdivision digits, and
read the appropriate endpoint in the inverse sorted-field table. Removing
the direction digit gives the next state's actual port number.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingPointers

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData
open CompressorRecords CompressorRecords.PhaseRecipe CompressorRecords.ShrinkSliceSweep
open ShrinkSurvivingFrames
open scoped Fin.CommRing

variable {w : ℕ} (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)

variable {pub state mem}

variable (H : Inputs)


/-- Read the absolute arc field at the selected dense motif ordinal. -/
theorem absolute_eval {a g : ℕ} (X : State a (packingLaneBits a g)) (m : X.packingData.Motif)
    (base : Word w)
    (dense : H.dense.eval pub state mem = ((ShrinkMotifOrder.stateNumber X m).val : Word w))
    (head : H.absoluteHead.eval pub state mem = base)
    (room : base.val + (ShrinkMotifOrder.stateNumber X m).val < 2 ^ w)
    (directory : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber base mem) :
    (H.absolute.eval pub state mem).val =
      (MotifAbsolute.absoluteIndex X.slots X.baseIndex m.val).val := by
  let index := ShrinkMotifOrder.stateNumber X
  have cell := directory (index m)
  change (mem (base.val + (index m).val)).val =
    (MotifAbsolute.absoluteIndex X.slots X.baseIndex (index.symm (index m)).val).val at cell
  rw [index.symm_apply_apply] at cell
  change (mem (H.absoluteHead.eval pub state mem + H.dense.eval pub state mem).val).val = _
  rw [head, dense, Fin.val_add, Fin.val_natCast,
    Nat.mod_eq_of_lt (by dsimp only [index]; omega : (index m).val < 2 ^ w), Nat.mod_eq_of_lt room]
  exact cell

section Arc

variable {V H₀ Tag L : Type} {d c N J nL pad : ℕ}
variable [AddCommGroup H₀] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H₀ Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)
variable (m : P.Motif) (t : Fin 4) (j : Fin (subdiv t))

/-- The genuine arc expression is the actual allocated rectangular record
number, with the original CD lane retained as its lowest digit. -/
theorem arc_eval
    (absolute : (H.absolute.eval pub state mem).val =
      (Slots.oldArcIndex P vertices tags lanes m.val).val)
    (laneCount : (H.lanes.eval pub state mem).val = nL)
    (bases : H.oldBases.eval pub state mem = (Slots.oldBaseArcCount N J d c : Word w)) :
    (H.arc subdiv t j).eval pub state mem =
      ((Slots.arcAddress P subdiv vertices tags lanes pad (.inl ⟨t, m, j⟩)).val : Word w) := by
  let i : Compression.SurvivingSlots.Id P.Motif subdiv := ⟨t, m, j⟩
  let old := P.baseMotifIndex vertices tags (P.baseMotif m)
  let l := lanes (P.sourceLane m)
  let stride := ∑ i, subdiv i
  have abs : (H.absolute.eval pub state mem).val = l.val + nL * old.val := absolute
  obtain ⟨div, mod⟩ := eval_divmod H.absolute H.lanes abs laneCount
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt l.isLt),
    Nat.div_eq_of_lt l.isLt, Nat.zero_add] at div
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.isLt] at mod
  have lanesWord : H.lanes.eval pub state mem = (nL : Word w) :=
    Fin.ext (laneCount.trans
      (Nat.mod_eq_of_lt (laneCount ▸ (H.lanes.eval pub state mem).isLt)).symm)
  have arc : (Slots.arcAddress P subdiv vertices tags lanes pad (.inl i)).val =
      ((old.val + Slots.oldBaseArcCount N J d c * t.val) * stride + j.val) * nL + l.val := by
    change l.val + nL * (j.val + stride * old.val +
      (Slots.oldBaseArcCount N J d c * stride) * t.val) = _
    ring
  rw [show (Slots.arcAddress P subdiv vertices tags lanes pad (.inl ⟨t, m, j⟩)).val = _ from arc]
  change (((H.absolute.div H.lanes).eval pub state mem +
    H.oldBases.eval pub state mem * (t.val : Word w))
      * (stride : Word w) + (j.val : Word w)) * H.lanes.eval pub state mem +
    (H.absolute.mod H.lanes).eval pub state mem = _
  rw [div, mod, bases, lanesWord]
  simp only [Nat.cast_add, Nat.cast_mul]

end Arc

end PairSimulation.ShrinkSurvivingPointers

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingRect
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse slot-table lookup at a surviving subdivision

The inverse array published by the shrinking slot construction keeps the
orientation in the middle of each rectangular slot number. The site is the
absolute endpoint of the selected arc, including its remaining lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingRect

open BurstRAM Compression Compression.State Compression.PackingData Compression.ShrinkEnergy
open Compression.ShrinkMotif
open CompressorRecords CompressorRecords.Slots CompressorRecords.SlotLevel
open CompressorRecords.SlotSchedule CompressorRecords.ShrinkSlots
open CompressorRecords.PortRefresh.ArgumentAddress _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingOperands

variable {a b g w : ℕ} {δ : ℝ} (X : State a (packingLaneBits a g))
variable (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ) (layout : Bool)
variable (width : X.packingData.Motif → Fin 4 → ℕ)
local notation "sub" => Shape.subdivisions (levelShape (b := b) X)
local notation "I" => X.shrinkStateIndex ready layout
local notation "Y" => X.shrinkOutputState layout sub width (I)
local notation "tags" => bitWordFinEquiv (packingTagBits (2 ^ a))
local notation "lanes" => bitWordFinEquiv g

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingRect.instDecidableEqBase
variable (m : X.packingData.Motif) (t : Fin 4) (dir : Bool)
variable (j : Fin ((levelShape (b := b) X).subdivisions t))

theorem site_index_eq (u : Site X.Base (BitWord (packingTagBits (2 ^ a))) (BitWord g)) :
    (siteIndex X.baseIndex tags lanes u).val = siteOrdinal (Y) (packedSiteEquiv u) := by
  let J := 2 ^ packingTagBits (2 ^ a)
  let n := 2 ^ g
  let v := (X.baseIndex u.1).val
  let k := (tags u.2.1).val
  let l := (lanes u.2.2).val
  change l + n * k + J * n * v = (k + J * v) * n + l
  ring

end PairSimulation.ShrinkSurvivingRect

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingSelected
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Surviving slice pointers on the selected shrinking graph

The old header identifies the absolute CD array, the retained inverse slot
array and the dense interval banks. The next header supplies the incidence
and width columns of the private packet's state. Only the selected motif and
the private map-job addresses vary between visits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingSelected

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData Compression.ShrinkEnergy
open Compression.ShrinkMotif
open CompressorRecords CompressorRecords.PhaseRecipe CompressorRecords.SlotLevel
open CompressorRecords.ShrinkSlots CompressorRecords.PortRefresh.ArgumentAddress
open CompressorRecords.ShrinkSliceSweep
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingOperands ShrinkSurvivingPointers NodeArguments
open scoped Fin.CommRing

variable {a b g w : ℕ} {δ : ℝ} (X : State a (packingLaneBits a g))
variable (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ) (layout : Bool)
variable (width : X.packingData.Motif → Fin 4 → ℕ)
local notation "s" => levelShape (b := b) X

variable (H : ShrinkSurvivingPointers.Inputs)
attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingSelected.instDecidableEqBase
variable (m : X.packingData.Motif) (t : Fin 4) (dir : Bool)
variable (j : Fin ((levelShape (b := b) X).subdivisions t))
variable {pub : Fin 5 → Word w} {state : Word w} {mem : Memory w}

/-- The runtime table expressions encode the selected motif, absolute CD and inverse-slot table
heads, residual lane count, and old base-arc count. -/
structure Published (heads : Heads) (absolute : Word w) : Prop where
  dense : H.dense.eval pub state mem = ((ShrinkMotifOrder.stateNumber X m).val : Word w)
  absoluteHead : H.absoluteHead.eval pub state mem = absolute
  inverseHead : H.inverseHead.eval pub state mem = (SlotLevel.inverseHead s heads : Word w)
  laneCount : (H.lanes.eval pub state mem).val = 2 ^ g
  oldBases : H.oldBases.eval pub state mem =
    (Slots.oldBaseArcCount (Fintype.card X.Base) (2 ^ packingTagBits (2 ^ a))
      (2 ^ a) (2 * 2 ^ a + 1) : Word w)


end PairSimulation.ShrinkSurvivingSelected

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPrefixWorkerFit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Motif selector word and clock bounds at reachable boundaries

The shrinking and refresh selectors use different native tables. Both accept
a fixed clock determined by the input length and the templates. The refresh
bound also covers the width cells emitted by the chosen continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.PrefixLevelScale

open Compression CursorBounds Filter DescriptorSpace

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- Fixed word-width contribution of the refresh selector for the schedule's expander and motif
tie order. -/
def refreshConstant := PortRefresh.termConstant S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh (RefreshBlockPlan.order B)

end CompressorRecords.PrefixLevelScale

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledGreedyRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform traffic of the shrinking assignment and level publishers

The greedy run contains all six native projection, preparation and read visits.
At each substep two scalar rows and one array-head row are published.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open Compression BurstRAM Greedy Greedy.WalkLayout
open PhaseRecipe DescriptorSpace

variable {w : ℕ}

/-- Charge of one generated field-publisher row, including the call itself. -/
def publisherRate {g : ℕ} (R : FormulaRow g) := 1+R.recipe.reads+(g+3)

/-- Sum the traffic rates of the two scalar publishers and the successor incidence and
table-head publisher for one substep. -/
def headerRate {a b : ℕ} (F : Shape) (p : Scalars.Pass a b) :=
  publisherRate (Scalars.advanceRow (.terminal a) p) + publisherRate (Scalars.advanceRow p
    (.terminal b)) +
    publisherRate (DescriptorHeads.publisher F)

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshStageSupport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory operands of the installed expander-refresh workers

The worker recipes only read the six inputs from the current level. The
admission grid and supply weights in the selected motif are fixed literals.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open BurstRAM PhaseRecipe

open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (demandLiterals)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (gridLiterals)

namespace PortRefresh.LevelRecipe

variable {w : ℕ} (D : ℕ → Prop) (pub : Fin 5 → BurstRAM.Word w) (state : Word w) (m : Memory w)

/-- At the given public words, state and memory, evaluating the six refresh level inputs reads
only addresses satisfying the supplied predicate. -/
structure InputReads (I : Input) : Prop where
  start : I.start.ReadsFrom D pub state m
  vertices : I.vertices.ReadsFrom D pub state m
  lanes : I.lanes.ReadsFrom D pub state m
  oldOut : I.oldOut.ReadsFrom D pub state m
  oldShift : I.oldShift.ReadsFrom D pub state m
  oldWidth : I.oldWidth.ReadsFrom D pub state m

open Compression

end PortRefresh.LevelRecipe
end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCoreHeader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Current header readback for the native refresh

The scalar publisher supplies the old vertex and residual lane counts. The
pointer publisher supplies the old incidence columns and the scratch origin.
These cells precede the first refresh array, so all stages of the native
refresh continue to read them at their original values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshCore

open BurstRAM Compression PhaseRecipe DescriptorSpace LevelFields PortRefresh NewSlots LevelRecipe
open scoped Fin.CommRing

variable {w : ℕ}

/-- Specifies the vertex count, residual-lane count, six incidence column heads and scratch
start in a level header that fits in memory. -/
structure Header (vertices g head start : ℕ) (old : IncidenceDirectory w)
    (m : Memory w) : Prop where
  room : head + 60 < 2 ^ w
  vertices_eq : m (head + 0) = word vertices
  residual : m (head + 3) = word (2 ^ g)
  incidence : ∀ c : Fin 6, m (head + 54 + c.val) = old.column c
  scratch : m (head + 60) = word start

end CompressorRecords.RefreshCore

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCopyPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The six successor - incidence copy launches in the refresh script

Each column resets its own cursor and reads its source and destination pointers
from the persisted physical headers. The fixed packet window copies the three
base - port columns and the three actual - port columns at their respective lengths.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshCopyPackets

open BurstRAM BlockPlanner DescriptorSpace Schedule Compression SourceTransport SourceOnline
  CopyIncidence
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- The scheduled visit that copies column c from the selected refresh output into the next
incidence directory. -/
abbrev visit (c : Fin 6) := RefreshBlockPlan.copyColumn B (BlockProgram.geometry B) S.steps
    (RefreshBlockPlan.input (BlockProgram.geometry B) S.steps (0 : Fin 6)) c
/-- The six column-copy visits in increasing column order. -/
abbrev visits := List.ofFn (visit B)
/-- The contiguous interval of the block script occupied by the six refresh output copies. -/
abbrev window : Window (BlockProgram.script B) (visits B) := BlockGroups.refresh B 2

variable {w g : ℕ} (base : Word w) (positions blocks t : ℕ) (Y : State (S.degreeExponent 0) g)
  (T U : IncidenceDirectory w)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Ports.data pt
local notation "first" => Script.levelsPerBlock scr * t
local notation "st" => (levelStart L (first) : Word w)
local notation "dataRegion" => Window.operandRegion scr L base

/-- Certifies the copy visit's row count, source and destination operand bank, and the region
from which its planner may read. -/
structure Operands (m : Memory w) (c : Fin 6) : Prop where
  stop : (visit B c).stop.eval pub st m = (rows Y c : Word w)
  bank : ∀ i : Fin 3, ((visit B c).params i).eval pub st m = copyPublic (T.column c) (U.column c) i
  supported : HeaderOperands.Supported dataRegion pub st m (visit B c)

open _root_.OAI.Computability.VPVNP.CompressorRecords.CopyIncidence (row_spec)

end CompressorRecords.RefreshCopyPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshFrontFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guarded refresh gather, directory and segment scans

The first two scans read only the old incidence columns. The offset scan reads the new
scratch columns, using the translated destination stored by the bundle scan. All three
write inside the selected level's allocation and return consecutive ordinal cursors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.FrontFrame

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh
open SourceTransport StageFrame Allocation NewSlots
open scoped Fin.CommRing

variable {w a g : ℕ}

/-- An address in one of the six old incidence columns within the specified segment count. -/
def OldCell (T : IncidenceDirectory w) (segments x : ℕ) : Prop :=
  ∃ c : Fin 6, (T.column c).val ≤ x ∧ x < (T.column c).val + segments

end CompressorRecords.PortRefresh.FrontFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshScheduledRuns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Source runs of the physical degree-refresh calendar

The external segments, internal term choice, selected supplies, expander
records and final lane-zero outputs run in order in the same memory. The
decomposition identifies every report of the complete refresh with the
corresponding finite recipe's source table, operand bank and tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open BurstRAM Schedule Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry

open SourceWalk (after_append)

namespace PortRefresh.Scheduled

open LevelRecipe NewSlots Allocation
open scoped Fin.CommRing

variable {w a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (c : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (old : IncidenceDirectory w) (start stride : ℕ)

local notation "s" => shape (t := t) E hdH conn F stride
local notation "J" => Stage s
local notation "term" => TermWorker.motifPass F ties (2^a*dH)
local notation "publicData" => TermWorker.motifData F ties finProdFinEquiv.symm w

/-- Actual checked instruction budget of each worker. -/
def fuel {shape₀ : LevelRecipe.Shape} (hd : shape₀.dH+1 ≤ shape₀.degree) (termCap : ℕ) : Stage shape₀ → ℕ
  | .gather => 24
  | .bundles => 28
  | .offsets => 33
  | .demand _ => 26
  | .term => termCap
  | .supply => 34
  | .rom _ => 12
  | .slot j => 1+(code (kindOf ((refreshSlots hd).symm j))).length
  | .base => 29

/-- Actual per-block selection tapes for the term worker. Every other stage receives an empty
choice list for each cursor it scans. -/
def tapes (j : J) : List (List Bool) :=
  match j with
  | .term => List.ofFn (blockTapes E hdH conn F X c w)
  | _ => List.replicate (j.limit X start - j.first) []

/-- A report sequence from this recipe's actual table, at its declared
initial cursor and using the original admitted branch. -/
def Source (cap : ℕ) (j : J) (m : Memory w) (rs : List (Report w)) : Prop :=
  let data := fun z ↦ j.nativeBank hd E ties X start old publicData (Fin.cast (j.worker_params hd term) z)
  let M := ((j.worker hd term).table.instantiate w data).program
  runSegment M (fuel hd cap j) (some (NewSlots.word j.first)) m
    (tapes (w := w) X E hdH conn F c start stride j) = some rs

end PortRefresh.Scheduled
end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshStageVisits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiplicities of the actual degree-refresh recipes

The flat scan of each recipe has exactly its interval's number of calls.
The expander ROM has one call per hardwired edge. The final base scan
visits only lane zero. These counts match the charged visit scopes in
the online directory budget.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Scheduled

open BurstRAM Schedule Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open LevelRecipe NewSlots Allocation
open scoped Fin.CommRing

variable {w a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (c : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (old : IncidenceDirectory w) (start stride : ℕ)

local notation "sh" => shape (t := t) E hdH conn F stride
local notation "J" => Stage sh

/-- The integral cursor difference; only the ROM starts from a nonzero edge ordinal. -/
def visits (j : J) := j.limit X start - j.first

end CompressorRecords.PortRefresh.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshTermDataFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheduler frames for the refresh demand, supply and expander-ROM workers

These three passes read and write inside the packed refresh allocation.
A single tie pass preserves every previously completed demand cell. Supply
visits preserve the term records and advance the supply prefix. Each fixed
ROM row starts at its own edge ordinal and fills the two reverse-edge cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TermDataFrame

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh
open Compression.DegreeRefresh SpectralGeometry SourceTransport NewSlots Allocation
open scoped Fin.CommRing

/-- The two premises a concrete deterministic source supplies to the guarded
scheduler scan. Native entry is required only at the actual active ordinals. -/
structure Scan {w : ℕ} {Q : Type*} (P : Plan) (program : BurstRAM.Program w Q)
    (fuel first N : ℕ) (inv : ℕ → Memory w → Prop) (events : Memory w → W w → List (Event w)) : Prop where
  native : ∀ j, first ≤ j → j < N → ∀ m, execute program fuel (program.start (j : W w)) m [] =
    some ⟨events m (j : W w), some ((j : W w)+1)⟩
  step : ∀ j, first ≤ j → j < N → ∀ m, inv j m →
    inv (j+1) (after m (events m (j : W w))) ∧
    Reads (InArena P) (events m (j : W w)) ∧ Writes (InArena P) (events m (j : W w))

end CompressorRecords.PortRefresh.TermDataFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshVerifiedStages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cursor and address checks for the complete native refresh schedule

The certified walk follows the actual selected term tape through the external
scans, demands, term row, supplies, fixed expander, slot scans and final base rows.
Old columns supply the first two scans. Every remaining access stays inside the
packed level. The resulting checks can be attached to the global online calendar.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.PortRefresh.Scheduled

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open LevelRecipe NewSlots Allocation StageFrame SourceTransport
open scoped Fin.CommRing

variable {w a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (c : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (old : IncidenceDirectory w) (start stride : ℕ)
local notation "P" => plan X a₀ dH t stride start
local notation "S₀" => shape (t := t) E hdH conn F stride
local notation "J" => Stage S₀
local notation "area" => TermDataFrame.InArena P

/-- The reports span the selected stage's cursor interval, read only at or above the lower
address bound and write only within the refresh allocation. -/
def StageBounds (low : ℕ) (j : J) (_ : Memory w) (rs : List (Report w)) : Prop :=
  Scanned j.first (j.limit X start) rs ∧ Reads (low ≤ ·) (eventLog rs) ∧ Writes area (eventLog rs)

end CompressorRecords.PortRefresh.Scheduled

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPayloadSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical intervals of a selected refresh

The old header and the refresh scratch precede the placement writes.
Both the scratch and placement fit before the live successor header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPayloadHistory

open BurstRAM BlockPlanner Compression DescriptorSpace PortRefresh.Allocation

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (base : Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent+g))

local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "cur" => Script.levelsPerBlock (BlockProgram.script B)*t+S.steps
local notation "head" => levelStart L cur
local notation "start" => arrayBase L cur
local notation "place" => tableBase L cur (4 : Fin 6)
local notation "s" => RefreshBlockPlan.shape B
local notation "P" => plan X (S.degreeExponent 0) (PortRefresh.LevelRecipe.Shape.dH s)
  (PortRefresh.LevelRecipe.Shape.ties s) (PortRefresh.LevelRecipe.Shape.stride s) start

/-- Address bounds for preserving the selected refresh payload through its final visits. -/
structure Space : Prop where
  live : cur+1 < (L).levels
  scratch_before : (P).supply ≤ place
  header_before : head+66 ≤ start
  array_before : start ≤ levelStart L (cur+1)
  placement_before : place+3*X.positions ≤ levelStart L (cur+1)
  header_first : levelStart L 0 ≤ head
  scratch_next : (P).stop ≤ levelStart L (cur+1)

end CompressorRecords.RefreshPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshHeaderGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The three live refresh header publications

The current graph's terminal header becomes the input header of the refresh.
The following two native reports publish the successor dimensions and the
successor's canonical incidence and scratch pointers.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshHeaders

open BurstRAM Compression BlockPlanner DescriptorSpace BlockHeaderRun Schedule SourceOnline
open PortRefresh.TraversalHeaders
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable (f : B.Entry → R) (hf : B.IsSolution f) {w g : ℕ} (base : Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent + g))
variable (c : Compression.Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

local notation "scr" => BlockProgram.script B
local notation "role" => Scalars.Pass.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent
local notation "ls" => BlockHeaderPlan.substep (BlockProgram.geometry B) S.steps role
/-- The interval at the beginning of the refresh group that publishes the level headers. -/
def window : Window scr ls := BlockGroups.refresh B 0

end CompressorRecords.RefreshHeaders

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshBeforeSelector
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choice-independent native refresh preparation

Before the motif selector runs, the gather, bundle and offset workers and all
ordered demand workers already determine their report sequences. Their only
numerical width requirement is that the sum of the old port widths fits a word.
The post-memory contains the exact demand at every block of the current graph.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.PortRefresh.Scheduled
open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open LevelRecipe NewSlots Allocation SourceTransport

variable {w a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K') (hd : dH+1 ≤ 2^a₀)
  (ties : Fin t ≃ Tie (2^a)) (old : IncidenceDirectory w) (start stride : ℕ)
local notation "S₀" => shape (t := t) E hdH conn F stride
local notation "J" => Stage S₀
local notation "term" => TermWorker.motifPass F ties (2^a*dH)
local notation "termData" => TermWorker.motifData F ties finProdFinEquiv.symm w

/-- The fixed deterministic worker, initialized from the current public bank, before any choice tape. -/
def PreSource (cap : ℕ) (j : J) (m : Memory w) (rs : List (Report w)) : Prop :=
  let data := fun z ↦ j.nativeBank hd E ties X start old termData (Fin.cast (j.worker_params hd term) z)
  let M := ((j.worker hd term).table.instantiate w data).program
  runSegment M (fuel hd cap j) (some (word j.first)) m (List.replicate (j.limit X start-j.first) []) = some rs

end CompressorRecords.PortRefresh.Scheduled

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCorePackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Actual expander-refresh packets in the complete compressor script

The calendar index includes all preceding shrinking levels and the three
refresh header publishers. At each index the script table is the native
worker used by the degree - refresh proof. The packet sequence reads the
original term tape and leaves the verified refreshed incidence and motif
arrays in its shared data memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshCore

open BurstRAM BlockPlanner Compression Compression.Refresh Compression.DegreeRefresh
open PortRefresh LevelRecipe SourceOnline

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- The block template's dimensions used to enumerate the refresh core stages. -/
abbrev shape := RefreshBlockPlan.shape B
/-- Level-header expressions at the block's refresh step, with table zero as the refresh arena. -/
abbrev input := RefreshBlockPlan.input (BlockProgram.geometry B) S.steps (0 : Fin 6)
/-- The ordered native stages of the refresh core for this template. -/
abbrev stages := LevelRecipe.order (shape B)
/-- The block-planner visits obtained by compiling each refresh core stage against the selected
level input. -/
abbrev entries := (stages B).map (RefreshBlockPlan.stage B (input B))

/-- The precise contiguous range of native refresh stages in one block. -/
def window : BlockPlanner.Window (BlockProgram.script B) (entries B) := BlockGroups.refresh B 1

/-- Embeds a stage's ordinal within the refresh core into the full block script. -/
def index (i : Fin (stages B).length) : Fin (BlockProgram.script B).size :=
  (window B).index (Fin.cast (List.length_map (RefreshBlockPlan.stage B (input B))).symm i)

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCanonicalNativeTapes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Canonical tapes and the physical term packets

Shrinking orders motifs by their dense bundle and CD rank and orders each
layout's supply by role. Refresh uses the base vertex number followed by
the residual lane and the expander's port-major supply order. In these
coordinates the term tapes of both native passes are the canonical worker
tapes of their actual mathematical choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.CanonicalWorker

open BurstRAM Compression Compression.Refresh SelectedTerms PairSimulation.LocalHistory
open PortRefresh
open scoped Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)

section Refresh

variable {g : ℕ} (X : State S.portExponent (S.portExponent+g))
variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (w : ℕ)

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockIndex (refreshStages)

/-- The refresh selector follows the gather, bundle and offset scans and
all the tie-demand scans. -/
def refreshTermIndex : Fin (RefreshCore.stages B).length := (refreshStages B).index

end Refresh

end CompressorRecords.CanonicalWorker

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceWindow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native AB visits in the fixed shrinking script

The AB section starts after the thirty-six demand and selection visits and
the twelve resident-list visits. Its scalar expressions read the current
level header before the scratch region. Every source stage therefore uses
the operands evaluated from its own chronological input memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockSlices

open BurstRAM PhaseRecipe BlockPlanner Compression ShrinkBlockInputs DescriptorSpace SourceTransport
open ShrinkABSliceRecipe
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

local notation "F" => BlockProgram.geometry B
local notation "O" => BlockProgram.arena B i.val 0

/-- The shrinking visits preceding the AB intersection window, including term selection and
construction of the resident lists. -/
def preceding :=
  let chosen := selectedInputs B F i O
  beforeSlices B F i O ++ ShrinkResidentsPlan.visits chosen (BlockProgram.arena B i.val 5)
    (LevelFields.atLevel i.val) (ShrinkBundlePlan.absoluteCD i.val (a i) O) (a i)

end CompressorRecords.BlockSlices

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gathering the two ends of the terminal wires from a shared assignment -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code VPVNP Compression PairSimulation TerminalGatherGeometry
noncomputable section

def widths {a g : ℕ} (X : State a g) := List.ofFn (fun i => tally (TerminalPrefix.width X i))

def edges {a g : ℕ} (X : State a g) (v : X.network.Site) (b : Bool) :=
  List.ofFn (fun j => tally (number X (arc X v b j)).val)

end
end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addressing the actual endpoint slots of a terminal vertex -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation
open TerminalGatherGeometry LocalHistory
noncomputable section

def inverse {a g : ℕ} (X : State a g) := List.ofFn fun i : Fin (TerminalPrefix.arcCount X) =>
  tally (number X (X.slots.actualGraph.target.symm ((edgeOrder X).entries i))).val

def firstSlot {a g : ℕ} (X : State a g) (v : X.network.Site) := ((siteOrder X).entries.symm v).val * 2^a

end
end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A physical candidate for the outer and shared-wire searches -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget TerminalWords
noncomputable section

/-- Read the directory and validate the shared word. The lookup context
retains the original log for the later local parser. -/
def withBanks (banks : LogQuery → Banks) (q : SharedQuery × WriteBytes) : Option SharedData :=
  let b := banks (q.1.1.1,q.2)
  (unpack (b.1.flatten,q.1.2)).map (fun bits => ((q.2,b),bits))

attribute [local irreducible] BlockProgram.script OnlineWorkspace.table source scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_OperandSpan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading native operand ranges from packed node arguments -/

namespace OAI.Computability.MultitapeWeakETH.OperandSpan

open IntegerMultiplication Code VPVNP BurstRAM Compression PairSimulation NodeArguments
open NativeGrid TerminalWords CompressorRecords
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open scoped Fin.CommRing
noncomputable section

/-- Read a run of bits at successive addresses from a single node tape. The
counter and addition use the native word width. -/
def span (q : Input) := (Iter.lineup q.2).map fun i => cell (q.1.1,address (q.1.2,i))

end
end OAI.Computability.MultitapeWeakETH.OperandSpan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Refresh operand addresses with child and parent on distinct tapes -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open VPVNP BurstRAM Compression Compression.Refresh Compression.DegreeRefresh CompressorRecords
open PortRefresh OperandInputs PhaseRecipe NewSlots PairSimulation.NodeArguments
open DescriptorSpace
open scoped Fin.CommRing
noncomputable section

/-- Each private bit packet starts at offset zero. The old and new inverse/width
columns still occupy their published native addresses. -/
def input (s : LevelRecipe.Shape) : Input :=
  let I := fromLevel s TraversalHeaders.level placement
  { I with parent := { I.parent with actualIn := TraversalHeaders.current 58, width := TraversalHeaders.current 59 } }

end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryRefreshQuery
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The refresh call's public operands on the retained chronological log -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP BurstRAM Compression CompressorRecords
open DyadicBudget DescriptorSpace PortRefresh StackInterpreter
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

def headerInput (q : RefreshQuery) : Tally × Tally := (q.1.1.1.1,q.1.1.2)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationMapResidentRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading a shrinking map occurrence and its demand-grid point

The count and ID arrays published in the old level's header at offsets 34
and 35 are indexed by packed site. Each ID has the dense motif ordinal
as its quotient by six and the party as its remainder. The quotient indexes
the term table published at offsets 36 and 37, whose first word selects
the demand-grid point for that occurrence.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.MapResidentRows

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData CompressorRecords LocalHistory
open MotifGrid MotifBlocks MotifConversion ShrinkMotif
open scoped Classical Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- The term-table ordinal of a shrinking motif. -/
abbrev ordinal (m : X.packingData.Motif) := (shrinkMotifOrder X).entries.symm m

end PairSimulation.MapResidentRows

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkRoleMapLabels
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Histogram exponents of a scheduled shrinking kernel

Every resident occurrence contributes its whole sequence of returned labels,
including repetitions. Counting these sequences in physical row order gives
the exponent of the corresponding entry in the common parameter alphabet.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkRole.MapWitness

open Compression Compression.PackingData Compression.ShrinkMotif NetworkKernel LocalHistory
open MotifGrid MotifBlocks MotifConversion CompressorRecords
open CompressorRecords.ShrinkSlots MapResidentRows
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkRole.MapWitness (names_eq)

variable {R : Type*} [CommRing R]

variable {K : Type*} [_root_.Field K] {S : BlockSchedule K} (B : S.Templates)
  (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps) {g : ℕ}
  (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
  (sel : X.ShrinkSelection B.shrink) (v : MapResidentRows.Site X)

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkRole.MapWitness.countsBase
variable (old : Placed (X.packingData.shrinkPlace (selectedLayout X B.shrink sel) ∘
    X.packingInputIso.site.symm) X.network.Half v)
  (parent : (X.shrinkNext B.shrink (S.shrink i) sel).network.Half v)

local notation "W" => B.shrinkPassWitnesses f hf i rfl X sel v old parent
local notation "side" => selectedLayout X B.shrink sel
local notation "call" => input B i X sel v old parent

set_option maxHeartbeats 2000000 in
-- The sum uses the dependent product in the scheduled reindexed witness.
/-- The exponent of one shrinking label is the sum of its multiplicities
over all resident occurrences of the kernel. -/
theorem exponent_count [DecidableEq (parameterData B.shrink).Entry]
    (x : (W).Choice) (label : (parameterData B.shrink).Entry) :
    (W).exponents x (.inl label) = ∑ q : X.packingData.ResidentMap side v,
      ((names B (call x.1 q)).getD []).count label := by
  let κ := f ∘ Sum.inl
  let ix (q : X.packingData.ResidentMap side v) :=
    let arg := call x.1 q
    entry B.shrink demandMass_pos arg.demand arg.payload arg.party arg.demandBits arg.supplyBits
  change (∑ q, (entryWitness κ (ix q)).exponents (x.2 q) label) = _
  apply Finset.sum_congr rfl
  intro q _
  rw [names_eq]
  exact entry_count κ (ix q) (x.2 q) label

end PairSimulation.ShrinkRole.MapWitness

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkMapEntry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running a selected resident shrinking map with its incident bit fields -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open CompressorRecords DescriptorSpace PhaseRecipe PairSimulation ShrinkBlockInputs MapResidentRows
open StackInterpreter MotifGrid MotifBlocks MotifConversion LocalHistory NativeGrid TerminalWords
open scoped Classical Fin.CommRing
noncomputable section

theorem label_poly : Poly label :=
  ((Code.Poly.const _).pair ((Poly.identity.pair (Code.Poly.const _)).compose capped_poly)).compose (Iter.facile _).poly

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SupplyCoordinates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The incident supply coordinates of a selected resident map -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication VPVNP Compression Compression.ShrinkMotif NetworkKernel PairSimulation
open LocalHistory MapResidentRows MotifEntry NodeArguments
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkPartyNative (movedHalf)
open _root_.OAI.Computability.VPVNP.Compression.PackingData (readSupplyEnd)
open _root_.OAI.Computability.VPVNP.Compression.ShrinkMotif (layoutCases_absorbed)
open scoped Classical
noncomputable section

/-- Move the parent packet to an equal site while preserving its independent half assignments. -/
def atSite {N : _root_.OAI.Computability.VPVNP.NetworkKernel.Network} {u v : N.Site} (h : u = v) (z : N.Half u) : N.Half v := movedHalf h z

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkKernelReader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the private kernel choice of a selected shrinking site -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif PairSimulation LocalHistory
open NetworkKernel CompressorRecords ShrinkBlockInputs ShrinkMap MotifConversion
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical Fin.CommRing
noncomputable section

/-- Parse the owned hidden edges once and pass the same keyed fields to all
resident maps. The local result retains the unconsumed private suffix. -/
def readKernel (hidden : HistorySite × Bits.Word → ShrinkHidden.Parsed)
    (kernel : ShrinkQuery → Option (List Tally)) (q : ShrinkReadQuery) : Option (List Tally × Bits.Word) :=
  let h := hidden (q.1.1,q.2)
  h.2.bind fun v => (kernel (q.1.1,q.1.2,h.1,v.1)).bind fun labels => some (labels,v.2)

theorem readKernel_poly {hidden : HistorySite × Bits.Word → ShrinkHidden.Parsed}
    {kernel : ShrinkQuery → Option (List Tally)} (hh : Poly hidden) (hk : Poly kernel) :
    Poly (readKernel hidden kernel) := by
  let h (q : ShrinkReadQuery) := hidden (q.1.1,q.2)
  have hc : Poly h := (show Poly (fun q : ShrinkReadQuery => (q.1.1,q.2)) by fun_prop).compose hh
  let X := ShrinkReadQuery × (List Bits.Word × Bits.Word)
  let query (q : X) : ShrinkQuery := (q.1.1.1,q.1.1.2,(h q.1).1,q.2.1)
  have call : Poly query := by
    exact (show Poly (fun q : X => q.1.1.1) by fun_prop).pair
      ((show Poly (fun q : X => q.1.1.2) by fun_prop).pair
        ((Easy.fst.poly.compose hc.fstCompose).pair (Easy.snd.compose Easy.fst).poly))
  let emit (q : X × List Tally) := some (q.2,q.1.2.2)
  have he : Poly emit := (Easy.snd.pair ((Easy.fst.compose Easy.snd).compose Easy.snd)).poly.compose Easy.some.poly
  let finish (q : X) := (kernel (query q)).bind (fun labels => emit (q,labels))
  have save : Poly finish := bind_poly [] (call.compose hk) he
  exact bind_poly ([],[]) hc.sndCompose save

theorem readKernel_iff (hidden : HistorySite × Bits.Word → ShrinkHidden.Parsed)
    (kernel : ShrinkQuery → Option (List Tally)) (q : ShrinkReadQuery) (labels : List Tally) (tail : Bits.Word) :
    readKernel hidden kernel q = some (labels,tail) ↔ ∃ ids fields,
      hidden (q.1.1,q.2) = (ids,some (fields,tail)) ∧ kernel (q.1.1,q.1.2,ids,fields) = some labels := by
  unfold readKernel
  cases e : hidden (q.1.1,q.2) with
  | mk ids body =>
    cases body with
    | none => simp
    | some v =>
      rcases v with ⟨fields,rest⟩
      cases h : kernel (q.1.1,q.1.2,ids,fields) <;> simp [h,eq_comm,and_comm]

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchBankReads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the selected and discarded bits on a packed switch -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open VPVNP Compression PairSimulation NearSquareRoot.Benes
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)
variable (v : site m g) (h : (state stages a g l).network.Half v)

def control (i : Fin (m+2)) (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :=
  flips t (stages i).1 (stages i).2 x

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Depth-first tape traversal of the placed child packets in a local witness -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code

variable {D : Type} (visit : Visit D)

/-- An ordered depth-first forest consumes one local packet at each visited site.
The suffix returned by a child becomes the input to its next sibling. -/
inductive Parses (ctx : D) : List Job → Bits.Word → Nat → Bits.Word → List Tally → Prop
  | nil (bits) : Parses ctx [] bits 0 bits []
  | cons {j jobs bits children next localLabels childSteps tail childLabels steps finalBits siblingLabels}
      (node : visit ((ctx,j),bits) = some ((children,next),localLabels))
      (descend : Parses ctx children next childSteps tail childLabels)
      (siblings : Parses ctx jobs tail steps finalBits siblingLabels) :
      Parses ctx (j::jobs) bits (1+childSteps+steps) finalBits (localLabels ++ childLabels ++ siblingLabels)

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A tape visitor for the three chronological witness roles -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code WitnessWalk CNFNetwork.SwitchFactor
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)

/-- A refresh has one child and consumes no further private bits after its packet. -/
def refreshKernel (run : RefreshQuery → Option (List Tally)) (q : ShrinkReadQuery) : Option (List Tally × Bits.Word) :=
  (run (q.1.1,q.1.2.1.2.headD [],q.1.2.2)).bind fun ls => some (ls,q.2)

def earlier (q : (VisitContext × Job) × Bits.Word) : NodeQuery :=
  (((((q.1.1.1.1,q.1.1.2),q.1.2.1.1.tail),q.1.2.1.2),q.1.2.2),q.2)

def leaf (K : ℕ) (q : (VisitContext × Job) × Bits.Word) : Option Answer :=
  bif sourceCheck K (q.1.1.1,q.1.2.1.2,q.1.2.2) then some (([],q.2),[]) else none

end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Space used on an accepted depth-first traversal -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code

variable {D : Type} (visit : Visit D) (ctx : D)

/-- A successful chronological list of visits, with the actual packets and
coefficient lists. Each visit can only shorten the unread prefix stream. -/
inductive Transcript : Store → List Job → Bits.Word → List Tally → Prop
  | done (tail labels) : Transcript (([],tail),labels) [] tail labels
  | step {job pending bits prior children next names jobs tail labels}
      (call : visit ((ctx,job),bits) = some ((children,next),names))
      (consumed : next.length ≤ bits.length)
      (rest : Transcript ((children ++ pending,next),prior ++ names) jobs tail labels) :
      Transcript ((job::pending,bits),prior) (job::jobs) tail labels

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessForestCodes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prefix codes and ordered emissions of a forest of private choices -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code

variable {D : Type} {visit : Visit D} {ctx : D}

/-- A derivation retains all local coefficient labels in visitation order. -/
def Accepts (visit : Visit D) (ctx : D) (js : List Job) (bits tail : Bits.Word) (labels : List Tally) :=
  ∃ n, Parses visit ctx js bits n tail labels

def Reads {X : Type} (visit : Visit D) (ctx : D) (jobs : List Job) (code : X → Bits.Word) (names : X → List Tally) :=
  ∀ bits tail labels, Accepts visit ctx jobs bits tail labels ↔ ∃ x, bits = code x ++ tail ∧ labels = names x

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkRank
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding every accepted traversal by a decreasing row weight -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code

variable {D : Type} {visit : Visit D} {ctx : D}

/-- Successful local visits on admissible packets preserve admissibility,
decrease the total pending weight, and return a shorter or equal stream. -/
def Descent (visit : Visit D) (ctx : D) (ok : Job → Prop) (weight : Job → ℕ) :=
  ∀ j, ok j → ∀ bits children next names, visit ((ctx,j),bits) = some ((children,next),names) →
    (∀ child ∈ children, ok child) ∧ (children.map weight).sum < weight j ∧ next.length ≤ bits.length

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessReplyBound
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding local replies on malformed private candidates -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (Meter.count)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (Meter.program)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (Meter.length)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (stored)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (fits)

variable {D : Type}

def replySize (jobs : List Job) := size (((jobs,([] : Bits.Word)),([] : List Tally)) : Store)

def SafeReply (degree room : ℕ) (bits : Bits.Word) (answer : Answer) : Prop :=
  answer.1.1.length ≤ degree ∧ replySize answer.1.1 ≤ room ∧ answer.1.2.length ≤ bits.length

instance instDecidableSafeReply (degree room : ℕ) (bits : Bits.Word) (a : Answer) : Decidable (SafeReply degree room bits a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

abbrev ReplyInput := (Tally × Bits.Word) × Answer

def gate (degree : ℕ) (q : ReplyInput) : Option Answer :=
  if SafeReply degree q.1.1.length q.1.2 q.2 then some q.2 else none

def boundedVisit (degree : ℕ) (room : D → Tally) (visit : Visit D) : Visit D := fun q =>
  (visit q).bind fun a => gate degree ((room q.1.1,q.2),a)

open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessPushNames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered coefficient labels of the factor expansion at a site -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code VPVNP NetworkKernel CompressorRecords PairSimulation LocalHistory
open scoped Classical
noncomputable section

variable {D L R : Type}
  [Fintype L]
  [CommRing R]
  {f : L → R}
  {N : _root_.OAI.Computability.VPVNP.NetworkKernel.Network}
  {hist : ℕ}
  (order : L ≃ Fin hist)
  (visit : Visit D)
  (ctx : D)

/-- The accepted private words are the canonical codes of the site factors,
with one ordered list of finite labels realizing each exponent vector. -/
def SiteSpec (P : SiteParsers f N) (job : SiteJobs N) : Prop :=
  ∀ u h, ∃ names : (P.witnesses u h).Choice → List (Fin hist),
    (∀ x l, (names x).count (order l) = (P.witnesses u h).exponents x l) ∧
    Reads visit ctx [job u h] (P.read u h).encode (fun x => (names x).map (tally ∘ Fin.val))

end
end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshDiagonal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two bit-string comparisons in a refresh entry -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open IntegerMultiplication Code VPVNP BurstRAM CompressorRecords PhaseRecipe Compression Compression.Refresh
open Compression.DegreeRefresh PortRefresh OperandInputs NewSlots StackInterpreter TerminalWords
open PairSimulation NodeArguments RefreshMapOperands NetworkKernel
open scoped Fin.CommRing
noncomputable section

variable {A : Type} [Codec A] (eval : Expr → Query A → Bits.Word) (ep : ∀ e, Poly (eval e))

/-- A length is the native word difference of the old endpoints. Read the same
number of bits from the old slot and the corresponding new external segment. -/
def compareSpan (start stop seg : Expr) (x : Query A) : Bool :=
  let len := capped (eval (stop.sub start) x,x.2.2)
  decide (OperandSpan.span ((x.2.1.1,eval start x),len) = OperandSpan.span ((x.2.1.2,eval seg x),len))

end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidueMonomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Modular numerators of monomials from chronological coefficient labels -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.TemplateArithmetic (factors)
open scoped Classical NumberField
noncomputable section

variable {I K : Type} [Fintype I] [Field K] [NumberField K] {hist m : ℕ}
    (order : I ≃ Fin hist) (f : I → K) (d : ℤ) (clear : ∀ i, IsIntegral ℤ ((d:K)*f i))
    (basis : Module.Basis (Fin m) ℤ (𝓞 K)) (ops : ResidueOps basis)

def coeff (i : Tally) : Rep := Iter.pick (constant basis 0)
  (List.ofFn (fun j : Fin hist => constant basis (numerator f d clear (order.symm j))),i)

abbrev MonomialQuery := (Tally × Tally) × List Tally

/-- The second unary input is the common denominator exponent at this site. -/
def monomial (q : MonomialQuery) : Rep :=
  let pad := (cutLists (ruler q.2,q.1.2)).2
  let xs := fill (constant basis (d : 𝓞 K)) pad ++ q.2.map (coeff order f d clear basis)
  foldRep ops.mul ((q.1.1,constant basis 1),xs)

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LocalResidue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete polynomial-time summation of the private index on a supplied pool -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code VPVNP NetworkKernel PairSimulation.LocalHistory
open ReaderEnumeration FactorizedCompression
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical NumberField
noncomputable section

variable {I K X : Type} [Fintype I] [Field K] [NumberField K] {hist m : ℕ}
    (order : I ≃ Fin hist) (f : I → K) (d : ℤ) (clear : ∀ i, IsIntegral ℤ ((d:K)*f i))
    (basis : Module.Basis (Fin m) ℤ (𝓞 K)) (ops : ResidueOps basis)
    (run : X × Bits.Word → Option (List Tally))

def valueAt (q : LocalArgs X × Bits.Word) : Rep :=
  (run (q.1.2,q.2)).elim (constant basis 0) fun ls => monomial order f d clear basis ops (q.1.1,ls)

def sumLocal (q : LocalSumQuery X) : Rep :=
  sumReps ops (q.1.1.1,q.2.map (fun word => valueAt order f d clear basis ops run (q.1,word)))

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionDegreeCoverage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degrees of map witnesses throughout a compressor execution

The witnesses and records are indexed by the same pass and selected term.
The sum of the recorded map degrees at a site therefore bounds every local
choice there. This property is preserved by joining procedures, assembling
a scheduled block, and repeating it.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

/-- The joint degree of a chosen kernel monomial is bounded by the degrees
of all map occurrences at its output site. -/
def StatePass.DegreeCovered {a g b n : ℕ} {X : State a g} (p : StatePass R X b n)
    (W : p.MapWitnesses κ) (rec : p.Records) : Prop :=
  ∀ i v x z c, (∑ label, (W i v x z).exponents c label) ≤ ∑ j, (rec i v).degree j

/-- Degree coverage at every site in every branch-dependent substep. -/
def StateExecution.DegreeCovered {a g b n : ℕ} {X : State a g} :
    (E : StateExecution R b n X) → E.MapWitnesses κ → E.Records → Prop
  | .done _, _, _ => True
  | .more p tail, W, rec =>
    p.DegreeCovered W.1 rec.1 ∧ ∀ i, (tail i).DegreeCovered (W.2 i) (rec.2 i)

namespace Procedure

variable {a b l d C m : ℕ} {μ : ℝ}

/-- The same degree bound for every admissible input state of a procedure. -/
abbrev DegreeCovered {P : Procedure R a b l d μ} (W : P.MapWitnesses κ) (B : P.RecordBounds C m) :=
  ∀ g n h X, (P.run g n h X).DegreeCovered (W g n h X) (B.records g n h X)

end Procedure

open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixRecordBounds)

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseIteration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite-cost disjoint worklist on sparse counting tapes -/

namespace OAI.Computability.MultitapeWeakETH.SparseIteration

open IntegerMultiplication Code Bits Strip
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data?)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (present)
open scoped Classical
noncomputable section

abbrev Work := List _root_.OAI.Computability.IntegerMultiplication.Bits.Word × Bool
abbrev Param := ((Tally × Tally) × Tally) × _root_.OAI.Computability.IntegerMultiplication.Bits.Word
-- The fields are volume, variable count, search allowance, and threshold.
abbrev Input := (Param × Tally) × Work

def front (xs : List _root_.OAI.Computability.IntegerMultiplication.Bits.Word) := xs.headD []

def clipped (cap : Tally) (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) := (cutLists (cap,w)).1

def prepend (q : (Tally × List _root_.OAI.Computability.IntegerMultiplication.Bits.Word) × List _root_.OAI.Computability.IntegerMultiplication.Bits.Word) : List _root_.OAI.Computability.IntegerMultiplication.Bits.Word :=
  clipped q.1.1 (front q.1.2) :: clipped q.1.1 (front q.1.2.tail) :: q.2

def positive (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) := !(w.filter id).isEmpty

variable (split : _root_.OAI.Computability.IntegerMultiplication.Bits.Word × _root_.OAI.Computability.IntegerMultiplication.Bits.Word → Option (List _root_.OAI.Computability.IntegerMultiplication.Bits.Word))
  (leaf : NativeGrid.CountQuery → _root_.OAI.Computability.IntegerMultiplication.Bits.Word)

def test (q : Input) := split (q.1.1.2,front q.2.1)
def answer (q : Input) := positive (leaf ((q.1.1.1.1.1,q.1.1.1.1.2,front q.2.1),q.1.1.1.2))

def visit (q : Input) : Work :=
  bif q.2.1.isEmpty then q.2 else
    bif present (test split q) then
      (prepend ((q.1.2,data? (test split q)),q.2.1.tail),q.2.2)
    else (q.2.1.tail,q.2.2 || answer leaf q)

def execute (q : Tally × (Param × Tally) × Work) :=
  ((fun w => visit split leaf (q.2.1,w))^[q.1.length] q.2.2).2

end
end OAI.Computability.MultitapeWeakETH.SparseIteration
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseNode
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A polynomial tape call identifying a sparse leaf or producing both disjoint children -/

namespace OAI.Computability.MultitapeWeakETH.SparsePreparation

open IntegerMultiplication Code Bits Strip Staff Carry StackInterpreter BitInterpreter
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSProgram SparseDFSRefinement SparsePriorityProgram
open _root_.OAI.Computability.MultitapeWeakETH.LeafSyntax (records)
open scoped Classical
noncomputable section

attribute [local irreducible] StructuredCalls.compiled SparseDFSProgram.selectCurrent SparseDFSProgram.branch Selector.selectorCoefficient

def branchFuelAt (C : ℕ) (q : Request) := tally (C*(4*q.2.length+3)^2+1)

end
end OAI.Computability.MultitapeWeakETH.SparsePreparation
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseRun
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A completed run of the tape worklist has the disjoint traversal's visit bound -/

namespace OAI.Computability.MultitapeWeakETH.SparseIteration

open IntegerMultiplication Code Bits Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse
open SparseDFSRefinement SparsePriorityProgram
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (positive)
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (clipped)
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (prepend)
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (answer)
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (test)
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (front)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data?)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (present)
open scoped Classical
noncomputable section

variable {n : ℕ}
  (split : _root_.OAI.Computability.IntegerMultiplication.Bits.Word × _root_.OAI.Computability.IntegerMultiplication.Bits.Word → Option (List _root_.OAI.Computability.IntegerMultiplication.Bits.Word))
  (leaf : NativeGrid.CountQuery → _root_.OAI.Computability.IntegerMultiplication.Bits.Word)
  (N h : ℕ)
  (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word)

def parameters (n N h : ℕ) (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) : Param × Tally :=
  ((((tally N,tally n),tally h),w),tally (SparseCountProgram.formulaBound n 3))

def work (s : Frontier n) : Work :=
  (s.pending.map (fun x => SparseCountProgram.encodeBody x.formula),decide (0 < s.total))

def Branches (n : ℕ) (split : _root_.OAI.Computability.IntegerMultiplication.Bits.Word × _root_.OAI.Computability.IntegerMultiplication.Bits.Word → Option (List _root_.OAI.Computability.IntegerMultiplication.Bits.Word)) (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) :=
  ∀ F : RawCNF n, Valid 3 F →
    let out := split (w,SparseCountProgram.encodeBody F)
    (out=none ∧ SparsePriority.select (ExecCNF.formulaSet F) (BinaryArithmetic.toNat w)=none) ∨
    ∃ c H, RawPriority 3 F (BinaryArithmetic.toNat w) c H ∧
      out=some [SparseCountProgram.encodeBody (childA F c H),SparseCountProgram.encodeBody (childB F c H)]

def Leaves (n : ℕ) (leaf : NativeGrid.CountQuery → _root_.OAI.Computability.IntegerMultiplication.Bits.Word) (N h : ℕ) (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) :=
  ∀ F : RawCNF n, Valid 3 F → SparsePriority.select (ExecCNF.formulaSet F) (BinaryArithmetic.toNat w)=none →
    value (leaf ((tally N,tally n,SparseCountProgram.encodeBody F),tally h)) = rawCount F

end
end OAI.Computability.MultitapeWeakETH.SparseIteration
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_VariableSetup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building the actual padded inputs from the canonical formula alone -/

namespace OAI.Computability.MultitapeWeakETH.VariableSetup

open IntegerMultiplication Code Bits Strip Staff Carry DyadicBudget VariableClock SparsePreparation SparseIteration
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse
open scoped Classical
noncomputable section

def regime (cut K d q : ℕ) : Regime Case where
  scale := charge cut K d q
  header i := send (input i)
  gauge := by
    apply (((Dom.const _ 2).mul (input_le cut K d q)).add (Dom.const _ 1)).mono
    intro i
    change size (input i) ≤ _
    have mass (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) : size w = 2*w.length+1 := by
      induction w with
      | nil => rfl
      | cons b w ih => simp [ih,Nat.mul_add]; omega
    exact (mass _).le

def query (cut K d q : ℕ) (w : Case → _root_.OAI.Computability.IntegerMultiplication.Bits.Word) (i : Case) :=
  let n := i.1
  let s := sparseBudget q n
  let N := volume cut K n s
  (tally (visits K n s), parameters n N (2^depth d N) (w i),([SparseCountProgram.encodeBody (raw i)],false))

end
end OAI.Computability.MultitapeWeakETH.VariableSetup
end


