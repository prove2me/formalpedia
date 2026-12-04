-- Prove2me | Definitions.hex_4d.hex_a3.Def_OAIQ684E006
-- name    : OAIQ684E006
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T17:42:29.54534+00:00
-- url     : https://prove2.me/theorems/4da311d4-9297-5459-a725-d0bcf59a92ad
-- title:
--   Definitions bundle OAIQ684E006 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 690 declarations of OpenAI's Lean: 466 definitions, 41 inductive types or structures, 3 instances and 180 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor.sourceCheck`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor.sourceInput`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor.sourceRead`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram.VolumeInput`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram.formulaContext`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram.prepare`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram.regime`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.encode`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.endRows`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.exchange`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.inputFactors`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.inputState`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.legal`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.localOK`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.paddedWords`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.routedHalf`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.siteLane`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.tables`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.validator`, `OAI.Computability.MultitapeWeakETH.CallProgram.Args`, `OAI.Computability.MultitapeWeakETH.CallProgram.Read`, `OAI.Computability.MultitapeWeakETH.CallProgram.State`, `OAI.Computability.MultitapeWeakETH.CallProgram.act`, `OAI.Computability.MultitapeWeakETH.CallProgram.capacity`, `OAI.Computability.MultitapeWeakETH.CallProgram.fail`, `OAI.Computability.MultitapeWeakETH.CallProgram.finish`, `OAI.Computability.MultitapeWeakETH.CallProgram.live`, `OAI.Computability.MultitapeWeakETH.DyadicBudget.searchWidth`, `OAI.Computability.MultitapeWeakETH.DyadicBudget.stepSize`, `OAI.Computability.MultitapeWeakETH.DyadicBudget.test`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.choiceFintype`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.destination`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.evaluate`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.indicatorParsers`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.instFintypeChoices`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.integralLocal`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.localSum`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.optionalReader`, `OAI.Computability.MultitapeWeakETH.FormulaRanks.encodeKey`, `OAI.Computability.MultitapeWeakETH.LeafSyntax.body` and 467 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_AddressProgram`, `MultitapeWeakETH_CNFNetwork`, `MultitapeWeakETH_CallCapacity`, `MultitapeWeakETH_CallProgram`, `MultitapeWeakETH_ChildPackets`, `MultitapeWeakETH_ChildScan`, `MultitapeWeakETH_DescriptorProgram`, `MultitapeWeakETH_DispatchProgram`, `MultitapeWeakETH_DyadicBudget`, `MultitapeWeakETH_EntryProgram`, `MultitapeWeakETH_ExternalMemoryProgram`, `MultitapeWeakETH_FactorizedCompression`, `MultitapeWeakETH_FormulaExpansion`, `MultitapeWeakETH_FormulaLanes`, `MultitapeWeakETH_FormulaSwitchProgram`, `MultitapeWeakETH_GridProgram`, `MultitapeWeakETH_HiddenLookup`, `MultitapeWeakETH_HistoryChildBank`, `MultitapeWeakETH_HistoryEvaluator`, `MultitapeWeakETH_HistoryField`, `MultitapeWeakETH_HistoryKernelSpec`, `MultitapeWeakETH_HistoryLayout`, `MultitapeWeakETH_HistoryPacket`, `MultitapeWeakETH_HistoryProgram`, `MultitapeWeakETH_HistoryRefreshQuery`, `MultitapeWeakETH_HistoryShrink`, `MultitapeWeakETH_HistoryStageDispatch`, `MultitapeWeakETH_HistoryVisit`, `MultitapeWeakETH_IncidenceRouting`, `MultitapeWeakETH_IntegralInstructions`, `MultitapeWeakETH_IntegralResidues`, `MultitapeWeakETH_IntegralStream`, `MultitapeWeakETH_LeafSyntax`, `MultitapeWeakETH_LocalResidue`, `MultitapeWeakETH_MotifAdmission`, `MultitapeWeakETH_MotifArguments`, `MultitapeWeakETH_MotifBuffers`, `MultitapeWeakETH_MotifCopies`, `MultitapeWeakETH_MotifFields`, `MultitapeWeakETH_MotifFixed`, `MultitapeWeakETH_MotifPorts`, `MultitapeWeakETH_MotifProgram`, `MultitapeWeakETH_MotifSelectors`, `MultitapeWeakETH_MotifSupply`, `MultitapeWeakETH_MotifTable`, `MultitapeWeakETH_NamedPackets`, `MultitapeWeakETH_NativeScale`, `MultitapeWeakETH_OperandSpan`, `MultitapeWeakETH_PackedFormula`, `MultitapeWeakETH_PackedSwitches`, `MultitapeWeakETH_PacketSpan`, `MultitapeWeakETH_PaddedSearch`, `MultitapeWeakETH_PlacedMemory`, `MultitapeWeakETH_PrivateCandidate`, `MultitapeWeakETH_RankProgram`, `MultitapeWeakETH_ReaderEnumeration`, `MultitapeWeakETH_RefreshOperands`, `MultitapeWeakETH_ResidentResults`, `MultitapeWeakETH_ResidueFold`, `MultitapeWeakETH_ResidueSweep`, `MultitapeWeakETH_RoutedFormula`, `MultitapeWeakETH_SearchWidth`, `MultitapeWeakETH_ShrinkHiddenPackets`, `MultitapeWeakETH_ShrinkHiddenRecipe`, `MultitapeWeakETH_ShrinkKernelReader`, `MultitapeWeakETH_SourceProgram`, `MultitapeWeakETH_SourceReader`, `MultitapeWeakETH_SparseLeafProgram`, `MultitapeWeakETH_StackInterpreter`, `MultitapeWeakETH_StreamExpansion`, `MultitapeWeakETH_SwitchChecks`, `MultitapeWeakETH_SwitchContraction`, `MultitapeWeakETH_SwitchPayloads`, `MultitapeWeakETH_TerminalBanks`, `MultitapeWeakETH_TerminalColumns`, `MultitapeWeakETH_TerminalFields`, `MultitapeWeakETH_TerminalLayout`, `MultitapeWeakETH_TerminalProgram`, `MultitapeWeakETH_TerminalSlots`, `MultitapeWeakETH_WitnessPushCodes`, `MultitapeWeakETH_WitnessPushNames`, `MultitapeWeakETH_WitnessWalk`, `MultitapeWeakETH_WitnessWalkClock`, `MultitapeWeakETH_WitnessWalkResult`, `MultitapeWeakETH_WordExpression`, `NearSquareRoot_CRTControlledBenesRun`, `NearSquareRoot_CRTControlledWord`, `NearSquareRoot_PrecisionPlacedSlot`, `VPVNP_CompressionBlockHistory`, `VPVNP_CompressionBoundedBind`, `VPVNP_CompressionHistory`, `VPVNP_CompressionPowerHistory`, `VPVNP_CompressionProcedureHistory`, `VPVNP_CompressorBundleSortedWidths`, `VPVNP_CompressorCurrentGraph`, `VPVNP_CompressorDemandFootprint`, `VPVNP_CompressorDescriptorHeads`, `VPVNP_CompressorDescriptorScalars`, `VPVNP_CompressorDescriptorSpace`, `VPVNP_CompressorExecutionCalendar`, `VPVNP_CompressorFlowFootprint`, `VPVNP_CompressorGreedyPacketWalk`, `VPVNP_CompressorGreedyRelocated`, `VPVNP_CompressorGreedyVisitWalk`, `VPVNP_CompressorOnlineFootprint`, `VPVNP_CompressorOnlineOrdinalForward`, `VPVNP_CompressorPrefixLevelScale`, `VPVNP_CompressorRecordGreedy`, `VPVNP_CompressorRecordGreedyPrepare`, `VPVNP_CompressorRecordGreedyWalk`, `VPVNP_CompressorRecordIncidenceLayout`, `VPVNP_CompressorRecordRefresh`, `VPVNP_CompressorRecordRefreshAllocation`, `VPVNP_CompressorRecordRefreshArgumentAddress`, `VPVNP_CompressorRecordRefreshDemandScan`, `VPVNP_CompressorRecordRefreshExternal`, `VPVNP_CompressorRecordRefreshNewSlots`, `VPVNP_CompressorRecordRefreshPrepare`, `VPVNP_CompressorRecordRefreshSupplyScan`, `VPVNP_CompressorRecordSlots`, `VPVNP_CompressorRecordsBundleKeys`, `VPVNP_CompressorRecordsBundleLists`, `VPVNP_CompressorRecordsBundleWidthScatter`, `VPVNP_CompressorRecordsController`, `VPVNP_CompressorRecordsCursor`, `VPVNP_CompressorRecordsDemandOutput`, `VPVNP_CompressorRecordsPhaseRecipe`, `VPVNP_CompressorRecordsRowRecipe`, `VPVNP_CompressorRecordsSelectedArena`, `VPVNP_CompressorRecordsSelectedFinish`, `VPVNP_CompressorRecordsSelectedScore`, `VPVNP_CompressorRecordsShrink`, `VPVNP_CompressorRecordsShrinkGraph`, `VPVNP_CompressorRecordsShrinkGreedy`, `VPVNP_CompressorRecordsShrinkGreedyLayout`, `VPVNP_CompressorRecordsShrinkGreedyPhases`, `VPVNP_CompressorRecordsShrinkHistory`, `VPVNP_CompressorRecordsShrinkInput`, `VPVNP_CompressorRecordsShrinkPlacement`, `VPVNP_CompressorRecordsShrinkPreimages`, `VPVNP_CompressorRecordsShrinkRankSpace`, `VPVNP_CompressorRecordsShrinkScan`, `VPVNP_CompressorRecordsShrinkTagColumn`, `VPVNP_CompressorRecordsShrinkWidthArena`, `VPVNP_CompressorRecordsShrinkWords`, `VPVNP_CompressorRefreshTraversalHeaders`, `VPVNP_CompressorScheduledGreedyRates`, `VPVNP_CompressorScriptWindow`, `VPVNP_CompressorSelectedDirectoryHistory`, `VPVNP_CompressorSelectedPayloadHistory`, `VPVNP_CompressorShrinkABSliceTable`, `VPVNP_CompressorShrinkBundleAbsolute`, `VPVNP_CompressorShrinkInputTerms`, `VPVNP_CompressorShrinkKernelSlices`, `VPVNP_CompressorShrinkMotifAbsolute`, `VPVNP_CompressorShrinkOutputAllocation`, `VPVNP_CompressorShrinkResidentDirectory`, `VPVNP_CompressorShrinkResidentLayout`, `VPVNP_CompressorShrinkSelectedSlices`, `VPVNP_CompressorShrinkSliceArrays`, `VPVNP_CompressorShrinkSliceSweep`, `VPVNP_CompressorShrinkSliceTable`, `VPVNP_CompressorShrinkTermInputs`, `VPVNP_CompressorShrinkTermSelection`, `VPVNP_CompressorSliceIndexedStarts`, `VPVNP_CompressorSliceSchedule`, `VPVNP_CompressorSlotAddresses`, `VPVNP_CompressorSlotCoreAccess`, `VPVNP_CompressorSlotNetwork`, `VPVNP_CompressorSlotOrder`, `VPVNP_CompressorSlotOwnerDecode`, `VPVNP_CompressorSlotSchedule`, `VPVNP_CompressorSlotState`, `VPVNP_CompressorSlotWidth`, `VPVNP_CompressorSlotWidthState`, `VPVNP_CompressorWindowPackets`, `VPVNP_DegreeRefreshCosts`, `VPVNP_DegreeRefreshPass`, `VPVNP_DegreeRefreshWidths`, `VPVNP_IteratedCompression`, `VPVNP_LiveHeaderUnique`, `VPVNP_PairNodeArguments`, `VPVNP_PairNodeChildHeader`, `VPVNP_PairNodeChildStage`, `VPVNP_PairPendingArguments`, `VPVNP_PairRefreshHalfDecoder`, `VPVNP_PairSelectedKernelReaders`, `VPVNP_PairSelectedPacketOrders`, `VPVNP_PairShrinkCallABI`, `VPVNP_PairShrinkCallHeader`, `VPVNP_PairShrinkHiddenCode`, `VPVNP_PairShrinkHiddenInputs`, `VPVNP_PairShrinkOldHalfAddresses`, `VPVNP_PairShrinkPreparedCall`, `VPVNP_PairShrinkRoleMapWitness`, `VPVNP_PairSimulationAssemblyBounds`, `VPVNP_PairSimulationDFSHooks`, `VPVNP_PairSimulationHistory`, `VPVNP_PairSimulationHistoryBounds`, `VPVNP_PairSimulationMapResidentRows`, `VPVNP_PairSimulationPrivateFields`, `VPVNP_PairSimulationVertexJobs`, `VPVNP_PairTraversalNativeRows`, `VPVNP_PairTraversalRoles`, `VPVNP_PrimedInputRAMChoices`, `VPVNP_PrimedInputRAMCopy`, `VPVNP_PrimedInputRAMExecution`, `VPVNP_PrimedInputRAMOpcodePaths`, `VPVNP_PrimedInputRAMRunEquiv`, `VPVNP_PrimedInputRAMSchedule`, `VPVNP_RAMChain`, `VPVNP_RAMPrivateLog`, `VPVNP_RAMSiteInput`, `VPVNP_RAMSuccessor`, `VPVNP_RAMTapeProcessorPublic`, `VPVNP_RAMTapeProcessorStartup`, `VPVNP_RAMTapePublicGeometryPorts`, `VPVNP_RAMTapeSiteRecordWords`, `VPVNP_RefreshHistory`, `VPVNP_RefreshProcedureRecords`, `VPVNP_ShrinkFieldBounds`, `VPVNP_ShrinkHistory`, `VPVNP_ShrinkProcedureHistory`, `VPVNP_ShrinkStateHistory`, `VPVNP_StatePassHistory`, `VPVNP_SurvivingSlots`.
--
--   **Imports.** It imports the published bundle `Def_SubexponentialSAT`; the bundles `OAIQ684E003` and `OAIQ684E004` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E009`, `OAIQ684E010`, `OAIQ684E011` and `OAIQ684E012`; the statements `OAI.Computability.MultitapeWeakETH.NativeGrid.Sweep.total_eq`, `OAI.Computability.MultitapeWeakETH.NativeGrid.Sweep.total_poly`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.constant_eq`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.prodReps_eq`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.residue_ops`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentFormula.hiddenDigits` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentFormula.mapDigits`; the proofs of `OAI.Computability.MultitapeWeakETH.NativeGrid.Sweep.total_eq`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.constant_eq`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.prodReps_eq`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentFormula.hiddenDigits` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentFormula.mapDigits`.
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
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CNFNetwork
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A closed bit network for the width-three counting problem

Each variable has a cyclic equality wire through its occurrences and one
additional site. The added site retains both assignments of an unused
variable. One literal wire leads from each occurrence to its clause.
-/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT VPVNP VPVNP.WireTensor Finset
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} (F : SAT.CNF (Fin n))

/-- The local constraint has direct access only to incident half-wires. -/
def localOK : (v : Site F) → (network F).Half v → Prop
  | .inl s, w =>
    (∀ t (eq : s = next F t), w.2 (.inl t) (congrArg Sum.inl eq) = w.1 (.inl s) rfl) ∧
    (∀ p (eq : s = atOcc F p), w.1 (.inr p) (congrArg Sum.inl eq) = w.1 (.inl s) rfl)
  | .inr c, w => ∃ l : ↥c.val, w.2 (.inr ⟨c,l⟩) rfl = l.val.positive

def tables (R : Type) [Semiring R] (v : Site F) (w : (network F).Half v) : R :=
  if localOK F v w then 1 else 0

def encode (a : SAT.Assignment (Fin n)) : Wire F → Bool
  | .inl s => a s.1
  | .inr p => a (varOf F p)

def legal (w : Wire F → Bool) : Prop :=
  ∀ v, localOK F v (edgeAssignment (src F) (dst F) w v)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledWord
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary word operations for routing tables

P192's stack programs compare both the lengths and the binary values of two words.
The length test ensures that distinct zero-padded keys stay distinct. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication IntegerMultiplication.Code

theorem easyWordEq : Easy (fun t : List Bool × List Bool => decide (t.1 = t.2)) := by
  let check (p : Bool × Bool × Bool) := p.1 && !(p.2.1 || p.2.2)
  have c := (Code.Iter.linked (X := Bool) (Y := Bool)).pair
    ((Bits.easy_more Easy.identity).pair (Bits.easy_more Easy.exchange))
  have H := c.compose (Easy.finite check)
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  apply Bool.eq_iff_iff.mpr
  change decide (t.1 = t.2) = true ↔
    ((decide (t.1.length = t.2.length)) && !(Bits.more (t.1,t.2) || Bits.more (t.2,t.1))) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff]
  have leftTest := Bits.more_lt t.1 t.2
  have rightTest := Bits.more_lt t.2 t.1
  constructor
  · intro eq
    have hr := (Bits.more_lt t.1 t.1).not.mpr (Nat.lt_irrefl _)
    have hz : Bits.more (t.1,t.1) = false := by simpa using hr
    simpa only [← eq] using And.intro (rfl : t.1.length = t.1.length) (And.intro hz hz)
  · rintro ⟨hlen,hleft,hright⟩
    apply Bits.word_inject _ _ hlen
    rw [hleft] at leftTest
    rw [hright] at rightTest
    simp only [Bool.false_eq_true, false_iff] at leftTest rightTest
    omega

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the switch decisions produced by the charged table compiler

The first column is consumed from the root to the leaves. The second is consumed
in the opposite order. At each layer the row is indexed by the current address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication.Code

/-- Both switch bits are indexed by the other bits of the current address. -/
def rawSetting (t : RawTable) (j : ℕ) (x : List Bool) : Bool × Bool :=
  (switchRow ((t,tally j),x)).2

theorem rawSetting_cons_zero (t : RawTable) (b : Bool) (x : List Bool) :
    rawSetting t 0 (b::x) = decisions ((t,[]),x) := by
  simp [rawSetting,switchRow]

theorem rawSetting_cons_succ (t : RawTable) (b : Bool) (x : List Bool) (j : ℕ) :
    rawSetting t (j+1) (b::x) = rawSetting (childTable t b) j x := by
  simp [rawSetting,switchRow,decisions,descend]

def applyRawStage (t : RawTable) (side : Bool) (j : ℕ) (x : List Bool) : List Bool :=
  let c := rawSetting t j x
  x.modify j (· ^^ (if side then c.2 else c.1))

theorem stage_zero (t : RawTable) (side b : Bool) (x : List Bool) :
    applyRawStage t side 0 (b :: x) = (b ^^ (label (rawLabels t) (side,x)).2) :: x := by
  cases side <;> simp [applyRawStage,rawSetting_cons_zero,decisions,descend]

theorem stage_succ (t : RawTable) (side b : Bool) (x : List Bool) (j : ℕ) :
    applyRawStage t side (j+1) (b::x) = b :: applyRawStage (childTable t b) side j x := by
  simp [applyRawStage,rawSetting_cons_succ]

def stageWord {d : ℕ} (t : RawTable) (side : Bool) (j : ℕ) (x : Word d) : Word d :=
  fun k => (applyRawStage t side j (List.ofFn x))[k.val]'(by simp [applyRawStage])

theorem ofFn_stageWord {d : ℕ} (t : RawTable) (side : Bool) (j : ℕ) (x : Word d) :
    List.ofFn (stageWord t side j x) = applyRawStage t side j (List.ofFn x) := by
  apply List.ext_getElem <;> simp [stageWord,applyRawStage]

theorem rawStage_involutive (t : RawTable) (side : Bool) (j : ℕ) :
    Function.Involutive (applyRawStage t side j) := by
  intro x
  induction x generalizing t j with
  | nil => simp [applyRawStage]
  | cons a x ih =>
    cases j with
    | zero => simp [stage_zero]
    | succ j => simp only [stage_succ,ih]

/-- Every emitted layer gives a self-inverse switch permutation. Axes past the
block's width act as the identity, allowing synchronized layers on different widths. -/
def stagePerm {d : ℕ} (t : RawTable) (side : Bool) (j : ℕ) : Equiv.Perm (Word d) :=
  let hi : Function.Involutive (stageWord (d := d) t side j) := fun x =>
    List.ofFn_injective (by rw [ofFn_stageWord,ofFn_stageWord,rawStage_involutive])
  ⟨stageWord t side j,stageWord t side j,hi,hi⟩

theorem stagePerm_apply {d : ℕ} (t : RawTable) (side : Bool) (j : ℕ) (x : Word d) (k : Fin d) :
    stagePerm t side j x k =
      let c := rawSetting t j (List.ofFn x)
      if j = k.val then x k ^^ (if side then c.2 else c.1) else x k := by
  simp [stagePerm,stageWord,applyRawStage,List.getElem_modify]

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IncidenceRouting
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing the incidences of a trivalent formula network

A site owns four addresses with the same prefix. The ends of every wire
occupy distinct ports, even for loops. Exchanging the ends is one permutation
of all addresses, to which the verified Beneš table compiler applies.
-/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT NearSquareRoot.Benes Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (F : SAT.CNF (Fin n))

def exchange {k : ℕ} (fit : Fintype.card (Site F) ≤ 2^k) (width : SAT.WidthAtMost 3 F) :
    Equiv.Perm (_root_.OAI.Computability.NearSquareRoot.Benes.Word (k+2)) :=
  Equiv.Perm.viaEmbedding (Equiv.sumComm (Wire F) (Wire F)) (addresses F fit width)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FormulaSwitchProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical preparation of the padded permutation and all its switch bits -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT NearSquareRoot NearSquareRoot.Benes IntegerMultiplication.Code
open scoped Classical
noncomputable section

variable {n k : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^k) (width : SAT.WidthAtMost 3 F)

def endRows (ends : List (End F)) : RawTable :=
  ends.map fun e => (List.ofFn (addresses F fit width e),List.ofFn (addresses F fit width e.swap))

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RankProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time rank computation for bounded-length syntax keys -/

namespace OAI.Computability.MultitapeWeakETH.FormulaRanks

open IntegerMultiplication.Code

/-- Zero is the end marker, so each syntax integer is stored one larger. -/
def encodeKey (k : List ℕ) : Key := k.map (fun a => tally (a+1))

end OAI.Computability.MultitapeWeakETH.FormulaRanks
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMChoices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing the internal primed bits of Section 11

The first pass visits the `2Rn` endpoint positions in flattened address order. At
the designated endpoint of each shared bit it branches once and writes that choice
to scratch. All initial memory outside those writes is preserved. No consistency
test on a primed sorting or successor message is part of this pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {N w : ℕ}

/-- A per-cell report, retaining the actual choice even when the overwritten word already
has the chosen value. `next` allows the caller to supply the encoded successor cursor. -/
def cellReport (own : Bool) (addr next : Word w) (bitWord : Bool → Word w) (b : Bool) : Report w :=
  ⟨if own then [.choice b, .write addr (bitWord b)] else [], some next⟩

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMCopy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assembling the inputs to the primed parses

The second pass of Section 11 copies the prescribed literal or a word from its designated
source to each rectangular output position. The first-pass scratch and header addresses
are separate from the output region. The machine copies the bits even when the assembled
primed message would fail a validator at a primed site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {N w : ℕ}

/-- The value of a copied input cell is either an immediate word or a word read from external
memory. -/
inductive CopySource (w : ℕ)
  | literal (value : Word w)
  | fetch (address : Word w)

/-- Read the indicated word, or take the literal without an external probe. -/
def CopySource.get (m : Memory w) : CopySource w → Word w
  | .literal v => v
  | .fetch a => m a.val

/-- Exact copy trace and successor cursor, including a source read when the word comes from
memory. -/
def copyReport (src : CopySource w) (dest next : Word w) (m : Memory w) : Report w :=
  ⟨match src with
    | .literal v => [.write dest v]
    | .fetch a => [.read a (m a.val), .write dest (m a.val)], some next⟩

theorem after_copyReport (src : CopySource w) (dest next : Word w) (m : Memory w) :
    after m (copyReport src dest next m).events = writeMemory m dest (CopySource.get m src) := by
  cases src <;> rfl

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMChain
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Successive calls with reset private memory and persistent external memory

A path is specified by its list of actual binary choices in each call. The
native run computes reads and addresses itself. A local replay uses the
reported values. Read consistency over the concatenated event log identifies
the two descriptions of a path, including when branches yield identical states.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

/-- Accepted native paths subject to a predicate on their computed reports.
This predicate will impose the exact global and per-call cost caps. -/
abbrev ActualPaths (P : Program w C) (fuel : ℕ) (initial : Word w) (m : Memory w)
    (withinCaps : List (Report w) → Prop) :=
  {bits : List (List Bool) // ∃ rs, runSegment P fuel (some initial) m bits = some rs ∧
    endState (some initial) rs = none ∧ withinCaps rs}

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMSuccessor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Successor messages and local RAM call validation

In Lemma 10.1, a successor message carries the cumulative cost and either
the running state or a halt. The last processor checks acceptance locally.
The site predicate reads its own reports and its two incident cuts. Its
unique consistent assignments recover precisely the bounded accepting call
chains, with read values still to be checked by the sorting network.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

/-- The bounds used for accepted paths in Lemma 10.1. -/
def withinCaps (S H : ℕ) (rs : List (Report w)) : Prop :=
  RAMBuckets.cost Report.probes rs ≤ S * H ∧ ∀ r ∈ rs, 1 + r.probes ≤ H

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMSiteInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Input string of a live or primed site

Section 9.2 uses a literal self-delimiting program prefix, the site's address,
four header bits, its incident communication bits, and zeros. The full string
is an input to the coefficient machine. The prescribed header word and address
are recovered from exactly the fields that appear on its input tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.ProcessorInput

open RAMLayout RAMSerialization

variable {d H w n : ℕ}

/-- The low four bits of the site's initialized word hold its header. -/
def headerWord (_hw : 4 ≤ w) (hdr : Header) : Word w :=
  (_root_.OAI.Computability.VPVNP.RAMSerialization.wordBits w).symm fun i => if h : i.val < 4 then hdr ⟨i.val, h⟩ else false

end BurstRAM.ProcessorInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_AddressProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the permuted address of every half-wire from the formula -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication.Code FormulaRanks NearSquareRoot.Benes
open scoped Classical
noncomputable section

variable {n k : ℕ} (F : SAT.CNF (Fin n)) (wd : SAT.WidthAtMost 3 F)

def formulaContext (k : ℕ) (F : SAT.CNF (Fin n)) := context (tally k,tally n,(Encoding.cnfNumbers F).map encodeKey)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.VPVNP_RAMPrivateLog
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear-scan private memory

A fresh call has an empty list of writes. Storing a word conses an address and
value, while loading scans from the head and defaults to zero. A write to a
previously used address therefore supersedes its older entries. Each scan
compares full words without ever iterating up to a supplied address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C D : Type*}

/-- Change only the private continuations of an instruction, including both
binary continuations and every possible read answer. -/
def CallAction.mapState (f : C → D) : CallAction w C → CallAction w D
  | .localStep c => .localStep (f c)
  | .branch g => .branch (fun b => f (g b))
  | .read a g => .read a (fun v => f (g v))
  | .write a v c => .write a v (f c)
  | .finish r => .finish r
  | .reject => .reject

namespace PrivateRAM

variable {p r k : ℕ}

/-- Use the instruction's register and control updates unchanged. In the
input configuration the private read operation is the linear scan, and in
every continuing output the writes are kept as a list. -/
def Instr.runLogged (i : Instr w p r k) (pub : Fin k → Word w) (l : LogConfig w p r) :
    CallAction w (LogConfig w p r) :=
  (i.run pub l.denote).mapState fun c => ⟨c.pc, c.persistent, c.reg, i.nextLog l⟩

/-- Resetting the private log is independent of the width of the address
space. Public data and the persistent state have the native interpretation. -/
def Machine.logProgram (M : Machine w p r k) : Program w (LogConfig w p r) where
  start s := ⟨M.entry, s, fun _ => 0, []⟩
  step l := (M.code l.pc).runLogged M.publicData l

end PrivateRAM
end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_StackInterpreter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteEntry _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteOutput _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time bounded execution of finite bit-stack tables

A unary clock lets the outer tape program call the existing RAM instruction
dispatcher. Halts are absorbing, so the caller may supply a uniform upper bound.
-/

namespace OAI.Computability.MultitapeWeakETH.StackInterpreter

open IntegerMultiplication.Code VPVNP.RAMTape
noncomputable section

variable {Q K X Y : Type}

instance instCodecLabelOfFintype [Fintype Q] : Codec (Label Q) := ⟨fun q => send (tally ((ordinal Q q.val).val))⟩

instance instFiniteStateLabel [Fintype Q] : FiniteState (Label Q) where
  finite := Finite.of_injective Label.val (fun _ _ => Label.ext)
  identify := by
    intro a b h
    have e : size (tally (ordinal Q a.val).val) = size (tally (ordinal Q b.val).val) := congrArg Tree.count h
    simp [size_tally] at e
    exact Label.ext ((ordinal Q).injective (Fin.ext e))

theorem label_size [Fintype Q] (q : Q) : size (Label.mk q) ≤ 2*Fintype.card Q+1 := by
  change size (tally _) ≤ _
  rw [size_tally,tally_length]
  have := (ordinal Q q).isLt
  omega

/-- A finite family of polynomial programs selected by a decoded control label. -/
theorem select_poly [Fintype Q] [Codec X] [Codec Y] (tag : X → Label Q) (ht : Poly tag)
    (f : Q → X → Y) (each : ∀ q, Poly (f q)) (fallback : X → Y) (base : Poly fallback) :
    Poly (fun x => f (tag x).val x) := by
  classical
  have loop (labels : List Q) :
      Poly (fun x => if (tag x).val ∈ labels then f (tag x).val x else fallback x) := by
    induction labels with
    | nil => simpa using base
    | cons q qs ih =>
      let test (z : Label Q) := decide (z.val=q)
      have choose := Poly.choose (ht.compose (Easy.finite test).poly) (each q) ih
      convert choose using 1
      all_goals try with_reducible_and_instances rfl
      funext x
      by_cases e : (tag x).val=q <;> simp [test,e]
  simpa using loop Finset.univ.toList

theorem get_pack [Fintype K] (k : K) (s : Stacks K) : get k (pack s) = s k := by
  simpa only [get,pack,Function.comp_apply,Equiv.symm_apply_apply] using Iter.entry (s ∘ (ordinal K).symm) (ordinal K k) []

theorem modifyAt_easy {A : Type} [Codec A] (f : A → A) (e : Easy f) (i : ℕ) :
    Easy (fun s : List A => s.modify i f) := by
  induction i with
  | zero =>
    convert Easy.listCase [] (((Easy.fst.compose e).pair Easy.snd).compose Easy.cons) using 1
    all_goals try with_reducible_and_instances rfl
    funext xs
    cases xs <;> rfl
  | succ i ih =>
    convert Easy.listCase [] ((Easy.fst.pair (Easy.snd.compose ih)).compose Easy.cons) using 1
    all_goals try with_reducible_and_instances rfl
    funext xs
    cases xs <;> rfl

theorem modify_easy [Fintype K] (k : K) (f : List Bool → List Bool) (e : Easy f) :
    Easy (modify k f) := modifyAt_easy f e _

theorem pop_easy : Easy popBits := by
  convert Easy.listCase (X:=Bool) [] Easy.snd using 1
  all_goals try with_reducible_and_instances rfl
  funext xs
  cases xs <;> rfl

theorem top_easy : Easy (List.head? (α:=Bool)) := by
  convert Easy.listCase none (Easy.fst.compose Easy.some) using 1
  all_goals try with_reducible_and_instances rfl
  funext xs
  cases xs <;> rfl

variable [Fintype Q] [Fintype K]

theorem op_poly (i : StackOp K Q) : Poly (op i) := by
  cases i with
  | push k b q => exact ((Easy.const (Label.mk q)).pair (Easy.snd.compose
      (modify_easy k _ (((Easy.const b).pair Easy.identity).compose Easy.cons)))).poly
  | pop k f => exact (((((Easy.snd.compose (get_easy k)).compose top_easy).compose
      (Easy.finite (fun z => Label.mk (f z)))).pair (Easy.snd.compose (modify_easy k _ pop_easy)))).poly
  | goto q => exact ((Easy.const (Label.mk q)).pair Easy.snd).poly
  | halt | choose => exact Poly.identity

theorem step_poly (code : StackCode K Q) : Poly (step code) :=
  select_poly Prod.fst Easy.fst.poly (fun q => op (code q)) (fun q => op_poly (code q)) id Poly.identity

theorem size_modify (f : List Bool → List Bool) (inc : ∀ x, size (f x) ≤ size x+2)
    (s : Bank) (i : ℕ) : size (s.modify i f) ≤ size s+2 := by
  induction s generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.modify_zero_cons,size_cons]; have := inc x; omega
    | succ i => simp only [List.modify_succ_cons,size_cons]; have := ih i; omega

theorem step_size (code : StackCode K Q) (p : Snapshot Q) :
    size (step code p) ≤ size p + (2*Fintype.card Q+3) := by
  have tail (s : List Bool) : size (popBits s) ≤ size s+2 := by
    cases s <;> simp [popBits]
    omega
  unfold step
  cases code p.1.val with
  | push k b q =>
    have inc := size_modify (b::·) (by intro x; simp; omega) p.2 (ordinal K k).val
    simp only [op,size_prod,modify]; have := label_size q; omega
  | pop k f =>
    have inc := size_modify _ tail p.2 (ordinal K k).val
    simp only [op,size_prod,modify]; have := label_size (f (get k p.2).head?); omega
  | goto q => simp only [op,size_prod]; have := label_size q; omega
  | halt | choose => simp [op]

theorem run_poly (code : StackCode K Q) : Poly (run code) :=
  Poly.rider _ (step_poly code) _ (step_size code)

omit [Fintype Q] in
theorem step_eq [DecidableEq K] {code : StackCode K Q} {q t : Q} {s u : Stacks K}
    (hs : StackStep code q s t u) : step code (⟨q⟩,pack s) = (⟨t⟩,pack u) := by
  cases hs <;> simp_all [step,op,get_pack,modify_pack,popBits]

omit [Fintype Q] in
theorem run_at_halt [DecidableEq K] {code : StackCode K Q} {q t : Q} {s u : Stacks K} {a : Bool} {j : ℕ}
    (hs : StackRuns code j q s t u) (halt : code t = .halt a) (fuel : ℕ) (enough : j ≤ fuel) :
    run code (tally fuel,(⟨q⟩,pack s)) = (⟨t⟩,pack u) := by
  simp only [run,ride_t,tally_length]
  induction hs generalizing fuel with
  | nil q s =>
    apply Function.iterate_fixed
    simp [step,op,halt]
  | cons h _ ih =>
    cases fuel with
    | zero => omega
    | succ f => rw [Function.iterate_succ_apply,step_eq h]; exact ih halt _ (by omega)

end
end OAI.Computability.MultitapeWeakETH.StackInterpreter
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DispatchProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A uniform deterministic tape implementation of native instruction dispatch -/

namespace OAI.Computability.MultitapeWeakETH.StackInterpreter

open IntegerMultiplication Code Staff Strip VPVNP RAMTape BurstRAM PrivateRAM
noncomputable section

variable {p r k w : ℕ}

/-- One fixed dispatcher reads its clock from the actual width and occupied
private-log portion of the bank. The callback and updated bank are both returned. -/
def dispatch (T : Template p r k) (q : Snapshot (Fin p)) : Snapshot (ISA.Callback p r) :=
  let start : Snapshot (ISA.State T) := (⟨ISA.entry T q.1.val⟩,q.2)
  let out := run (ISA.code T) (tally (portClock r k q.2),start)
  (⟨(ISA.resume? T out.1.val).getD .reject⟩,out.2)

attribute [local irreducible] run ISA.code ISA.entry ISA.resume? portClock

/-- A fresh native call installs its persistent word and zeroed public and
register words and clears the private store. -/
def start (T : Template p r k) (s : List Bool) : Snapshot (Fin p) :=
  (⟨T.entry⟩,pack (fresh r k s))

end
end OAI.Computability.MultitapeWeakETH.StackInterpreter
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RoutedFormula
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact counting after one simultaneous permutation of the incidence bits -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT NearSquareRoot.Benes VPVNP Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (F : SAT.CNF (Fin n))

def paddedWords {A : Type} (source : Wire F ↪ A) :
    (Wire F → Bool) ≃ {x // Padded F source x} where
  toFun w := ⟨Function.extend source w (fun _ => false),fun i hi => Function.extend_apply' _ _ _ hi⟩
  invFun x e := x.val (source e)
  left_inv w := funext (source.injective.extend_apply w (fun _ => false))
  right_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ Set.range source
    · obtain ⟨e,rfl⟩ := hi
      exact source.injective.extend_apply (fun e => x.val (source e)) (fun _ => false) e
    · exact (Function.extend_apply' (fun e => x.val (source e)) (fun _ => false) i hi).trans (x.property i hi).symm

/-- A table at a site reads the original bits of its source ports and the
permuted bits of its destination ports. Other reads have no effect. -/
def routedHalf {A : Type} (addr : End F ↪ A) (x y : A → Bool) (v : Site F) : (network F).Half v :=
  (fun e _ => x (addr (.inl e)),fun e _ => y (addr (.inr e)))

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Widths on the refreshed slots

Each port has one concatenated external field, one field per internal expander
arc, and zero bits on every padding arc. This module charges the resulting
actual slots in the paper's normalization and derives the bound (7.3) from
the internal motif's bound with masses divided by the old arc mass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.DegreeRefresh

variable {B : Type*} [Fintype B] {D dH d₀ : ℕ}

omit [Fintype B] in
/-- For fixed degrees and motif coefficients, every new slot has width
bounded by a constant times one plus the maximum old width. The same bound
applies to the concatenated fields read by the external segment ties. -/
theorem newWidths_max_le (hd : dH + 1 ≤ d₀) (hD : 0 < D)
    (target : Equiv.Perm (B × Fin D)) (lane : B × Fin D → Equiv.Perm (Fin D))
    (w : Widths B D) (s : B → Fin D × Fin dH → ℕ) {H' C : ℝ} (hH : 0 ≤ H') (hC : 0 ≤ C)
    (hterm : ∀ z, (∑ e, (s z e : ℝ) ^ 2 / ((D : ℝ) / d₀)) ≤
      H' * (∑ t : Tie D, (tieWidth target lane w z t : ℝ) ^ 2) + C)
    {W : ℕ} (hw : ∀ e i, w e i ≤ W) (u : B × Fin D) (k : Fin d₀) :
    (newWidths hd w s u k : ℝ) ≤
      max (D : ℝ) (Real.sqrt (((D : ℝ) / d₀) * (H' * Fintype.card (Tie D) + C))) * (W + 1) := by
  let q := (D : ℝ) / d₀
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr (by omega))
  let A := q * (H' * Fintype.card (Tie D) + C)
  have hA : 0 ≤ A := mul_nonneg hq.le (add_nonneg (mul_nonneg hH (Nat.cast_nonneg _)) hC)
  have hW : 0 ≤ (W : ℝ) + 1 := by positivity
  obtain ⟨i | h | j,rfl⟩ := (refreshSlots hd).surjective k
  · simp only [newWidths, Equiv.symm_apply_apply, Nat.cast_sum]
    have hx : (∑ j : Fin D, (w u j : ℝ)) ≤ ∑ _ : Fin D, ((W : ℝ) + 1) :=
      Finset.sum_le_sum fun j _ ↦ (Nat.cast_le.mpr (hw u j)).trans (le_add_of_nonneg_right zero_le_one)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)
  · simp only [newWidths, Equiv.symm_apply_apply]
    have ht (t : Tie D) : tieWidth target lane w u.1 t ≤ W := by
      unfold tieWidth incoming
      split_ifs <;> exact hw _ _
    have htSum : (∑ t : Tie D, (tieWidth target lane w u.1 t : ℝ) ^ 2) ≤
        (Fintype.card (Tie D) : ℝ) * ((W : ℝ) + 1) ^ 2 := by
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦
        pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (tieWidth target lane w u.1 t))
          ((Nat.cast_le.mpr (ht t)).trans (le_add_of_nonneg_right zero_le_one)) 2
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
    have hsum := Finset.single_le_sum (s := Finset.univ) (fun (i : Fin D × Fin dH) _ ↦
      div_nonneg (sq_nonneg (s u.1 i : ℝ)) hq.le) (Finset.mem_univ (u.2,h))
    have hsmall := (div_le_iff₀ hq).mp (hsum.trans (hterm u.1))
    have hC' := le_mul_of_one_le_right hC (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) W]
      : 1 ≤ (W : ℝ) + 1) (n := 2))
    have hscale := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left htSum hH) hC') hq.le
    have hs : (s u.1 (u.2,h) : ℝ) ≤ √A * (W + 1) := by
      apply (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hW)).mp
      rw [mul_pow, Real.sq_sqrt hA]
      exact hsmall.trans (hscale.trans_eq (by unfold A; ring))
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW)
  · simp only [newWidths, Equiv.symm_apply_apply, Nat.cast_zero]
    exact mul_nonneg ((Nat.cast_nonneg D).trans (le_max_left _ _)) hW

end Compression.DegreeRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local histories of placed wire kernels

A term of (7.1) sends each complete old vertex to one new vertex. At a fixed
new vertex the recursive expansion visits precisely this placement fiber and
its local maps and fields. For a selected sequence of terms, Theorem 7.1 bounds
both the occurrence count and the largest field or individual map-entry degree
by exponentiating a constant per compressor block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

open scoped Classical

end NetworkKernel

namespace Compression

open NetworkKernel
open scoped Classical

variable {a b g n : ℕ}

variable {R : Type*} [CommSemiring R] {X : State a g}

/-- A substep supplies its local records on every branch, even when its topology
and placement depend on the selected terms. -/
abbrev StatePass.Records (p : StatePass R X b n) :=
  (i : p.step.Choice) → (p.step.term i).output.Site → SiteRecords

/-- The substep count and width estimates needed by the history recursion. -/
def StatePass.Bounded (p : StatePass R X b n) (rec : p.Records) (C : ℕ) : Prop :=
  ∀ i, (∀ v, (rec i v).count + Fintype.card ((p.step.term i).Preimage v) ≤ C) ∧
    TermChain.largest (rec i) + 1 ≤ C * (X.maxWireWidth + 1) ∧
    (p.next i).maxWireWidth ≤ TermChain.largest (rec i)

namespace StateExecution

/-- Local site records for every pass and each branch-dependent continuation of the execution,
with the unit record at a terminal state. -/
def Records {a g : ℕ} {X : State a g} : StateExecution R b n X → Type 1
  | .done _ => PUnit
  | .more p tail => p.Records × ((i : p.step.Choice) → (tail i).Records)

/-- The recursive data contains exactly the terms selected by this execution path. -/
noncomputable def termChain {a g : ℕ} {X : State a g} (E : StateExecution R b n X) :
    E.Records → (z : E.Choices) → TermChain R X.network (E.finalState z).network :=
  match E with
  | .done _ => fun _ _ => .done _
  | .more p tail => fun rec z => .more (p.step.term z.1) (rec.1 z.1)
      ((p.output_eq z.1).symm ▸ (tail z.1).termChain (rec.2 z.1) z.2)

/-- Every pass on every branch satisfies its local bounds with constant `C`, controlling record
and preimage counts, field widths and map-entry degrees. -/
def Bounded (C : ℕ) {a g : ℕ} {X : State a g} (E : StateExecution R b n X) : E.Records → Prop :=
  match E with
  | .done _ => fun _ => True
  | .more p tail => fun rec => p.Bounded rec.1 C ∧ ∀ i, (tail i).Bounded C (rec.2 i)

end StateExecution
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PackedSwitches
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A packed Beneš stage as a lifted slot graph

A full address consists of a processor lane and a local offset. At a fixed
stage the switch can change at most one lane coordinate. Two outgoing slots
carry all addresses from a given lane. Additional ports have width zero.
-/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open NearSquareRoot.Benes VPVNP VPVNP.Compression
open scoped Classical
noncomputable section

def flips {g l : ℕ} (t : RawTable) (side : Bool) (j : ℕ) (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :=
  let c := rawSetting t j (List.ofFn x)
  if side then c.2 else c.1

/-- The output lane equals the input lane plus the fixed displacement of
the chosen slot. Switches on an offset bit stay within the same lane. -/
theorem stage_lane {g l : ℕ} (t : RawTable) (side : Bool) (j : ℕ) (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :
    lane (stagePerm t side j x) = lane x + shift g j (flips t side j x) := by
  funext i
  change bit (stagePerm t side j x (i.castAdd l)) =
    bit (x (i.castAdd l)) + shift g j (flips t side j x) i
  rw [stagePerm_apply]
  change bit (if j = i.val then x (i.castAdd l) ^^ flips t side j x else x (i.castAdd l)) =
    bit (x (i.castAdd l)) + shift g j (flips t side j x) i
  by_cases h : j = i.val <;> cases f : flips t side j x <;> simp [shift,h,bit_flip]

variable {m a g l : ℕ}

theorem target {stages : Fin (m+2) → Bool × ℕ} (ha : 2 ≤ 2^a) (t : RawTable)
    (i : Fin (m+2)) (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :
    let s := stages i
    let p := selected ha (flips t s.1 s.2 x)
    ((state stages a g l).slots.actualGraph.target ((i,lane x),p)).1 =
      (finRotate _ i,lane (stagePerm t s.1 s.2 x)) := by
  dsimp only
  rw [stage_lane]
  change (_,_) = (_,_)
  congr 1
  change lane x + shift _ _ _ = _
  congr 2
  cases h : flips t (stages i).1 (stages i).2 x <;> simp [selected]

theorem positions (stages : Fin (m+2) → Bool × ℕ) (a g l : ℕ) :
    (state stages a g l).positions = (m+2)*2^g := by
  change Fintype.card (Fin (m+2) × BitWord g) = _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_congr (bitWordFinEquiv g),Fintype.card_fin]

theorem width_bound (stages : Fin (m+2) → Bool × ℕ) (a g l : ℕ) :
    (state stages a g l).maxWireWidth ≤ 2^l := by
  apply Finset.sup_le
  intro e _
  change (if _ then 2^l else 0) ≤ 2^l
  split
  · exact le_rfl
  · exact Nat.zero_le _

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchPayloads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

def switchAt (i : Fin (m+2)) : Equiv.Perm (_root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :=
  stagePerm t (stages i).1 (stages i).2

def portAt (i : Fin (m+2)) (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :=
  selected ha (flips t (stages i).1 (stages i).2 x)

theorem portAt_lt (i : Fin (m+2)) (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :
    (portAt stages t ha i x).val < 2 := by
  unfold portAt selected
  split <;> simp

def edgeAt (i : Fin (m+2)) (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) : (state stages a g l).network.Edge :=
  ((i,lane x),portAt stages t ha i x)

theorem edgeAt_dst (i : Fin (m+2)) (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :
    (state stages a g l).network.dst (edgeAt stages t ha i x) =
      (finRotate _ i,lane (switchAt stages t i x)) := target ha t i x

def offsetAt (i : Fin (m+2)) (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :
    Fin ((state stages a g l).width ((i,portAt stages t ha i x),lane x)) :=
  ⟨(packed g l x).2.val, by
    change _ < if _ then _ else _
    rw [ite_eq_left (portAt_lt stages t ha i x)]
    exact (packed g l x).2.isLt⟩

/-- Physical clamp on a site's outgoing half-wires. -/
def Clamped (v : (state stages a g l).network.Site) (z : (state stages a g l).network.Half v) : Prop :=
  ∀ (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) (hx : lane x = v.2) (s : Fin (2^a)) (hs : s.val < 2),
    s ≠ portAt stages t ha v.1 x →
      z.1 (v,s) rfl ⟨(packed g l x).2.val,by
        change _ < (if _ then _ else _)
        rw [ite_eq_left hs]
        exact (packed g l x).2.isLt⟩ = false

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchChecks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.NetworkKernel.History.branchChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.NetworkKernel.Term.pushChoice_exponents _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- The bit at a local offset before the switch. -/
def emit (v : site m g) (b : (state stages a g l).network.Half v) (s : Fin (2^l)) :=
  let x := addressAt v.2 s
  b.1 (edgeAt stages t ha v.1 x) (by simp [edgeAt,state,State.network,Refresh.actualWireGraph,x])
    (offsetAt stages t ha v.1 x)

/-- Read the address that the preceding switch routed to this offset. -/
def receive (v : site m g) (b : (state stages a g l).network.Half v) (s : Fin (2^l)) :=
  let i := (finRotate _).symm v.1
  let x := (switchAt stages t i).symm (addressAt v.2 s)
  b.2 (edgeAt stages t ha i x) (by rw [edgeAt_dst]; simp [x,i]; rfl)
    (offsetAt stages t ha i x)

def Checks (v : site m g) (b : (state stages a g l).network.Half v) : Prop :=
  Clamped stages t ha v b ∧ (v.1 ≠ 0 → emit stages t ha v b = receive stages t ha v b)

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchContraction
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contraction of the packed lifted switch state -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open NearSquareRoot.Benes VPVNP VPVNP.Compression VPVNP.NetworkKernel Finset
open scoped Classical
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)
variable {R : Type} [CommSemiring R]

abbrev Validator (g l : ℕ) (R : Type) := BitWord g → (Fin (2^l) → Bool) → (Fin (2^l) → Bool) → R

def factors (f : Validator g l R) : Factors R (state stages a g l).network :=
  fun (v : site m g) b => if Checks stages t ha v b then
    if v.1 = 0 then f v.2 (emit stages t ha v b) (receive stages t ha v b) else 1
  else 0

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FormulaLanes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Formula validation at the input and output banks of the packed lanes -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT NearSquareRoot.Benes VPVNP VPVNP.Compression
open PackedSwitches Finset
open scoped Classical
noncomputable section

variable {n g r : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^(g+r))
    (width : SAT.WidthAtMost 3 F)

def siteLane (v : Site F) : BitWord g := lane (siteCode F fit v)

/-- Test the source clamp on the current lane before evaluating its local
formula factors. Each site uses just the offsets of its incident ports. -/
def validator (R : Type) [CommSemiring R] : Validator g (r+2) R :=
  fun v input output =>
    let source := Function.Embedding.inl.trans (addresses F fit width)
    if ∀ s, addressAt (g:=g) (l:=r+2) v s ∉ Set.range source → input s = false then
      ∏ u, if siteLane F fit u = v then
        tables F R u (fun e _ => input (portOffset F fit width (.inl e)),
          fun e _ => output (portOffset F fit width (.inr e))) else 1
    else 0

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PackedFormula
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realization of the formula count on a state of the iterated compressor -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT NearSquareRoot.Benes VPVNP VPVNP.Compression
open PackedSwitches Finset
open scoped Classical
noncomputable section

/-- The input state depends only on degree and width parameters. For a given
volume cutoff the same slot graph serves every formula. -/
def inputState (a g r : ℕ) : State a g :=
  state (stages (g+(r+2)) (by omega)) a g (r+2)

/-- The initial factors use the switch table supplied by the caller. -/
def inputFactors {n a g r : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^(g+r))
    (width : SAT.WidthAtMost 3 F) (ha : 2 ≤ 2^a) (table : RawTable) (R : Type) [CommSemiring R] :
    NetworkKernel.Factors R (inputState a g r).network :=
  factors (stages (g+(r+2)) (by omega)) table ha (validator F fit width R)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Instantiate the greedy visit at the specified word width with register four as its return
register and no public operands. -/
def visitMachine (w arity n : ℕ) := (template (visitCode arity n) 4).instantiate w Fin.elim0

theorem effect_memory {k r : ℕ} {op : Op r k} {pub : Fin k → Word w} {s : Word w}
    {rs out : Regs w r} {m final : Memory w} {e : Event w}
    (he : op.effect pub s rs m = some (e, out, final)) : update m e = final := by
  cases op <;> simp only [Op.effect, Option.some.injEq, Prod.mk.injEq] at he
  all_goals first
    | obtain ⟨rfl, rfl, rfl⟩ := he; rfl
    | split at he <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at he
  all_goals obtain ⟨rfl, rfl, rfl⟩ := he; rfl

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCursor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Level-zero records of the compressor

Six parallel columns are indexed by a base or actual port number. At either
granularity the outgoing column stores an incoming port, and the incoming
column gives the unique outgoing port. Two additional columns give the base
arc's displacement and the actual arc's width. Every cell in these columns
has a direct address in the current level. To query a width at an incoming
port, follow that port's incoming entry into the width column.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM CursorNetwork Compression CursorRAM

/-- A state-independent incidence directory for the native descriptor stages. -/
structure IncidenceDirectory (w : ℕ) where
  /-- Base address of the column mapping each outgoing base port to its incoming mate. -/
  baseOut : Word w
  /-- Base address of the inverse column mapping each incoming base port to its outgoing mate. -/
  baseIn : Word w
  /-- Base address of the lane-displacement column indexed by outgoing base port. -/
  shift : Word w
  /-- Base address of the column mapping each outgoing actual port to its incoming mate. -/
  actualOut : Word w
  /-- Base address of the inverse column mapping each incoming actual port to its outgoing
  mate. -/
  actualIn : Word w
  /-- Base address of the arc-width column indexed by outgoing actual port. -/
  width : Word w

namespace IncidenceDirectory

variable {w a l : ℕ}

/-- Encode a base port as its base-site number times the degree plus its slot. -/
def basePort (X : State a l) (e : X.Base × Fin (2^a)) : Word w :=
  encode w ((X.baseIndex e.1).val * 2^a + e.2.val)

/-- Encode an actual port by combining the base-site index, binary lane number, and slot in
that order. -/
def actualPort (X : State a l) (e : (X.Base × BitWord l) × Fin (2^a)) : Word w :=
  encode w (((X.baseIndex e.1.1).val * 2^l + (bitWordFinEquiv l e.1.2).val)*2^a + e.2.val)

/-- Complete base and actual incidence records of a state. -/
structure Represents (T : IncidenceDirectory w) (X : State a l) (m : Memory w) : Prop where
  baseOut : ∀ e, m (T.baseOut + basePort X e).val = basePort X (X.slots.base.target e)
  baseIn : ∀ e, m (T.baseIn + basePort X e).val = basePort X (X.slots.base.target.symm e)
  shift : ∀ e, m (T.shift + basePort X e).val = encode w (bitWordFinEquiv l (X.slots.displacement e)).val
  actualOut : ∀ e, m (T.actualOut + actualPort X e).val = actualPort X (X.slots.actualGraph.target e)
  actualIn : ∀ e, m (T.actualIn + actualPort X e).val = actualPort X (X.slots.actualGraph.target.symm e)
  width : ∀ e, m (T.width + actualPort X e).val = encode w (X.width ((e.1.1,e.2),e.1.2))

/-- Use these same base records in the greedy operand scans. -/
def greedyTables (T : IncidenceDirectory w) (a : ℕ) (labels zero : Word w) : Greedy.PortTables w :=
  ⟨encode w (2^a), T.baseOut, T.baseIn, T.shift, labels, zero⟩

end IncidenceDirectory

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordIncidenceLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The three actual columns use the common state-relative slot numbering. -/
structure ActualColumns (T : IncidenceDirectory w) (X : State a l) (m : Memory w) : Prop where
  actualOut : ∀ e, m (T.actualOut + actualPort X e).val = actualPort X (X.slots.actualGraph.target e)
  actualIn : ∀ e, m (T.actualIn + actualPort X e).val = actualPort X (X.slots.actualGraph.target.symm e)
  width : ∀ e, m (T.width + actualPort X e).val = encode w (X.width ((e.1.1,e.2),e.1.2))

/-- Base forward, base inverse, displacement, actual forward, actual inverse and width. -/
def column (T : IncidenceDirectory w) : Fin 6 → Word w :=
  ![T.baseOut, T.baseIn, T.shift, T.actualOut, T.actualIn, T.width]

end CompressorRecords.IncidenceDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsController
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native controller for the compressor's directory of stages

Each directory row contains a worker tag, initial and exclusive final cursors,
and a padded bank of public operands. The controller snapshots the row before
writing the active frame. Its five public words are the frame base, directory
base, ordinal cell, row-count cell, and dispatch-tag cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Controller

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem after_append (m : Memory w) (a b : List (Event w)) :
    after m (a++b) = after (after m a) b := List.foldl_append

end CompressorRecords.Controller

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

/-- Pointers to the six incidence columns in the native directory order. -/
def incidenceHead (level : ℕ) (c : Fin 6) := levelStart L level + L.shape.scalarFields + c.val

/-- Pointers to the record tables of the particular compressor pass. -/
def tableHead (level : ℕ) (a : Fin L.shape.tables) :=
  levelStart L level + L.shape.scalarFields + 6 + a.val

/-- Native scans pack the incidence columns with their actual row count. The
unused part of the reserved region stays available as blank space. -/
def incidenceBase (level rows : ℕ) (c : Fin 6) := incidenceStart L level + c.val * rows

/-- Starting address of the specified rectangular table within the level. -/
def tableBase (level : ℕ) (a : Fin L.shape.tables) := arrayBase L level + a.val * tableWords L

theorem levelStart_mono : Monotone (levelStart L) := by
  intro i j hij
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

/-- Packed column heads as used by the typed incidence directory. -/
def packedIncidence (w level rows : ℕ) : IncidenceDirectory w :=
  let col (c : Fin 6) := CursorRAM.encode w (incidenceBase L level rows c)
  ⟨col 0, col 1, col 2, col 3, col 4, col 5⟩

end CompressorRecords.DescriptorSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SurvivingSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Incidences of the surviving slots in a shrinking step

Section 7.2 of *VP and VNP differ over every field* splits each surviving
supply edge of type `t` into the same number of slots at every motif.
Each of the packed roles A, B, D occurs equally often at every site.
Counting by type gives the same incoming and outgoing degree at every site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open SurvivingSlots

variable {V H Tag L : Type*} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Before filling the deficit, every packed position has exactly
`d * Q * ∑ t, subdiv t` outgoing and incoming arcs in either layout. -/
theorem survivingSlot_degree (hc : 2 ≤ c) (layout : Bool) (subdiv : Fin 4 → ℕ) (s : Site V Tag L) :
    Fintype.card {i : Id P.Motif subdiv //
      endpoint (P.survivingRole layout) (sourceRole layout) i = s} =
      d * (3 * (2 ^ c * d) / 4) * ∑ t, subdiv t ∧
    Fintype.card {i : Id P.Motif subdiv //
      endpoint (P.survivingRole layout) (targetRole layout) i = s} =
      d * (3 * (2 ^ c * d) / 4) * ∑ t, subdiv t := by
  have hrole (k : PackedRole) (v : Site V Tag L) :
      Fintype.card {m : P.Motif // P.survivingRole layout k m = v} = d * (3 * (2 ^ c * d) / 4) := by
    cases k with
    | a => exact P.card_roleA hc v
    | b => exact P.card_roleB hc v
    | d => exact P.card_roleD hc layout v
  exact ⟨card_endpoint _ _ _ hrole s, card_endpoint _ _ _ hrole s⟩

end Compression.PackingData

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

/-- Both endpoint identifiers and one interval in the external word. An endpoint consists
of its block, its slot and its old port. Its first two components also locate the external
slot at which this interval is read. -/
structure SegmentRecord (B : Type*) (D : ℕ) where
  /-- The outgoing segment identified by its source bundle and numbered port. -/
  outgoing : Arc B D
  /-- The same segment's incoming bundle and translated port at the destination. -/
  incoming : Arc B D
  /-- Starting bit offset of the segment in the concatenation ordered by source port. -/
  offset : ℕ
  /-- Number of bits contributed by this segment to its external bundle. -/
  width : ℕ

/-- Generate the record of an old actual arc in source-bundle coordinates. -/
def outgoingRecord (a : Arc (V × L) D) : SegmentRecord (V × L) D :=
  ⟨a, (bundleTarget G a.1, bundlePort G port a.1 a.2),
    (numberedField (Equiv.refl _) (bundleWidths port w a.1) a.2).start, groupedWidths port w a⟩

variable (P : SlotGraph (Fin D) dH) (hD : 1 < D) (hd : dH + 1 ≤ d₀)

section Numbered

open BurstRAM BurstRAM.PrivateRAM

/-- The source-major index is invertible by quotient and remainder with divisor `D`. -/
def numbered {B : Type*} {n D : ℕ} (order : B × Fin D ≃ Fin n) : Refresh.Arc B D ≃ Fin (n * D) :=
  (order.prodCongr (Equiv.refl (Fin D))).trans finProdFinEquiv

end Numbered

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

/-- A numbered external segment of a dyadic refresh, indexed by its base vertex, lane, bundle
port, and segment port. -/
abbrev DyadicArc (V L : Type) (a : ℕ) := Refresh.Arc (V × L) (2 ^ a)

/-- The numerical source identifier used as the persistent scan cursor. -/
def idWord (fit : n * 2 ^ a ≤ 2 ^ bits) (e : DyadicArc V L a) : BurstRAM.Word bits :=
  Fin.castLE fit (numbered ord e)

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshCosts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost of each admitted expander-motif term

Apply the fixed block of Theorem 6.1 with unit mass on each internal tie
and mass `D / d₀` on each expander arc. A payload is admitted by its weighted
norm. Its wire carries both that payload and the common list of selectors.
The same padded widths are used in the actual slots for the energy bound and
the maximum-width bound.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.DegreeRefresh

open MotifBlocks MotifGrid MotifConversion

variable {D dH d₀ : ℕ} {k : Type*} [Field k]
variable {P : MotifSelector.Supply (Fin D) (Fin D × Fin dH)} {H H' : ℝ}

variable (F : RefreshBlock k P d₀ H H')

/-- A surviving motif entry uses one scalar parameter per block repetition.
This number is bounded linearly in the maximum old width for a fixed port count. -/
theorem term_repetitions_le (b : Tie D → ℕ) {W : ℕ} (hw : ∀ t, b t ≤ W) :
    repetitions F b ≤ Fintype.card (Tie D) * W := by
  rw [repetitions_eq F (fun _ ↦ zero_lt_one)]
  unfold FixedBlock.repetitions MotifWidths.copies
  rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr F.scale_pos)]
  have hN : widthNorm (realWidths Refresh.tieMass) (fun t ↦ (b t : ℝ)) ≤
      (Fintype.card (Tie D) : ℝ) * W := by
    unfold widthNorm
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simp only [realWidths, Refresh.tieMass, Rat.cast_one, div_one, mul_pow]
    have hs := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦
      pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (b t)) (Nat.cast_le.mpr (hw t)) 2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_pow (by decide : 0 < 2) : (Fintype.card (Tie D) : ℝ) ≤ _)
      (sq_nonneg _))
  rw [Nat.cast_mul]
  exact hN.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast F.scale_pos))

variable {V E L : Type*} [Fintype V] [Fintype E] [Fintype L]
  [AddCommGroup E] [AddCommGroup L]

omit [Fintype V] [Fintype E] [Fintype L] in
/-- For every admitted collection of block choices the same bound on field
lengths works at all the actual slots, independently of the old graph and lanes. -/
theorem admitted_actual_width (G : LiftedSlots V D (E × L)) (port : E ≃ Fin D)
    (hd : dH + 1 ≤ d₀) (hD : 0 < D) (hH' : 0 ≤ H')
    (w : (V × Fin D) × (E × L) → ℕ) (v : V × L → Fin D × Fin dH → ℕ)
    (hadmit : ∀ z, v z ∈ outerIndices F
      (tieWidth (bundleTarget G) (bundlePort G port) (bundleWidths port w) z)) {W : ℕ} (hw : ∀ a, w a ≤ W) (a : ((V × Fin D) × Fin d₀) × L) :
    let b := tieWidth (bundleTarget G) (bundlePort G port) (bundleWidths port w)
    let s := fun z ↦ supplyWidths F (b z) (v z)
    (actualWidths hd port w s a : ℝ) ≤
      max (D : ℝ) (Real.sqrt (((D : ℝ) / d₀) *
        (H' * Fintype.card (Tie D) + max 0 F.energyConstant))) * (W + 1) := by
  apply newWidths_max_le hd hD (bundleTarget G) (bundlePort G port) _ _ hH' (le_max_left _ _)
    (fun z ↦ (termWidths_energy F hD (by omega) _ _ (hadmit z)).trans
      (add_le_add_right (le_max_right 0 F.energyConstant) _))
  exact fun _ _ ↦ hw _

end Compression.DegreeRefresh

namespace Compression.Refresh

open DegreeRefresh SpectralGeometry

variable {k : Type*} [Field k] {D dH d₀ : ℕ} {K K' : ℝ}
variable {V E L : Type} [Fintype V] [Fintype E] [Fintype L] [AddCommGroup E] [AddCommGroup L]
  (G : LiftedSlots V D (E × L)) (port : E ≃ Fin D) (w : (V × Fin D) × (E × L) → ℕ)
  (P : RegularArcGraph (Fin D) dH) (hdH : 0 < dH) (hconn : (arcSupportGraph P.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply P hdH hconn) d₀ K K') (hD : 1 < D) (hd : dH + 1 ≤ d₀)

include hD

omit [Fintype V] [Fintype E] [Fintype L] in
/-- All external, internal and padding widths in an admitted branch of
`expanderRefreshStep` obey the same linear bound in the largest old field. -/
theorem expander_branch_width_le (hK' : 0 ≤ K') (c : BlockChoices G port w P hdH hconn F)
    {W : ℕ} (hw : ∀ a, w a ≤ W) (a : ((V × Fin D) × Fin d₀) × L) :
    (actualWidths hd port w (blockSupplyWidths G port w P hdH hconn F c) a : ℝ) ≤
      max (D : ℝ) (Real.sqrt (((D : ℝ) / d₀) *
        (K' * Fintype.card (Tie D) + max 0 F.energyConstant))) * (W + 1) := by
  have ha (z : V × L) := (c z).property
  simp only [blockDemandWidths_eq] at ha
  have he : blockSupplyWidths G port w P hdH hconn F c = fun z ↦ MotifConversion.supplyWidths F
      (tieWidth (bundleTarget G) (bundlePort G port) (bundleWidths port w) z) (c z).val := by
    funext z
    exact congrArg (fun b ↦ MotifConversion.supplyWidths F b (c z).val)
      (congrFun (blockDemandWidths_eq G port w) z)
  rw [he]
  exact
    admitted_actual_width F G port hd (by omega) hK' w (fun z ↦ (c z).val) ha hw a

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree refresh on dyadic compression states

A degree-`2^a` state spends `a` of its binary lane coordinates on the ports
of the expander. The next state has degree `2^a₀` and the remaining `g`
lane coordinates. Its positions, energy and largest width are related to
the old state by the estimates of Section 7.3 on each admitted branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Refresh

open NetworkKernel SpectralGeometry DegreeRefresh MotifConversion

variable {a g a₀ dH : ℕ} {k : Type*} [Field k] {K K' : ℝ}
variable (X : State a (a + g))

variable (P : RegularArcGraph (Fin (2 ^ a)) dH) (hdH : 0 < dH)
  (hconn : (arcSupportGraph P.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply P hdH hconn) (2 ^ a₀) K K')
  (hD : 1 < 2 ^ a) (hd : dH + 1 ≤ 2 ^ a₀)

variable {R : Type*} [CommRing R] (κ : (parameterData F).Entry → R) (hκ : (parameterData F).IsSolution κ)

/-- The field bound of the degree refresh, stated on the full output state. -/
theorem dyadicRefreshNext_width (hK' : 0 ≤ K') (c : DyadicRefreshChoice X P hdH hconn F)
    {W : ℕ} (hW : ∀ e, X.width e ≤ W) (e : ((X.Base × Fin (2 ^ a)) × Fin (2 ^ a₀)) × BitWord g) :
    ((dyadicRefreshNext X P hdH hconn F hD hd c).width e : ℝ) ≤
      max ((2 ^ a : ℕ) : ℝ) (Real.sqrt ((((2 ^ a : ℕ) : ℝ) / (2 ^ a₀ : ℕ)) *
        (K' * Fintype.card (Tie (2 ^ a)) + max 0 F.energyConstant))) * (W + 1) :=
  expander_branch_width_le (splitSlots X) (bitWordFinEquiv a) (splitWidths X)
    P hdH hconn F hD hd hK' c (fun _ ↦ hW _) e

end Compression.Refresh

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
/-- A position before shrinking, with its base site, tag, residual lane, color mask, and slot
label. -/
abbrev Old (V : Type) (a g : ℕ) := Position V (BitWord a) (BitWord (J a)) (BitWord g) (colors a)

/-- Concatenate the binary packing tag above the residual-lane bits to form the low part of a
site number. -/
def lowNumber (v : BitWord (J a) × BitWord g) : ℕ :=
  join g (bitWordFinEquiv (J a) v.1).val (bitWordFinEquiv g v.2).val

/-- Number a packed site by concatenating the ordered base vertex with the tag-and-lane number. -/
def packedNumber (order : V ≃ Fin n) (v : Packed V a g) : ℕ :=
  join (J a + g) (order v.1).val (lowNumber v.2)

/-- Number an old position in base, mask, slot-label, tag, and residual-lane order. -/
def oldNumber (order : V ≃ Fin n) (x : Old V a g) : ℕ :=
  join (J a + g) (join a (join (colors a) (order x.1.1).val
    (bitWordFinEquiv (colors a) x.2.1).val) (bitWordFinEquiv a x.2.2).val) (lowNumber x.1.2)


/-- Old sites are scanned in the original state numbering. -/
def oldIndex (order : V ≃ Fin n) : Old V a g ≃ Fin (n * 2^(packingLaneBits a g)) :=
  (packingInputSites V a g).trans ((order.prodCongr (bitWordFinEquiv _)).trans finProdFinEquiv)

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

/-- An arc in the pre-shrink graph, carrying the source port, lane information, and mask used
to classify it into a packed bundle. -/
abbrev OldArc (V : Type) (a g : ℕ) := Arc V (BitWord a) (BitWord (J a)) (BitWord g)
    (2^a) (colors a)

/-- Scan each physical outgoing slot, keeping the separate parallel-port numbers. -/
def oldArcOrder : OldArc V a g ≃ Fin ((n*2^(packingLaneBits a g))*2^a) :=
  let endpoints : OldArc V a g ≃ Old V a g × Fin (2^a) :=
    ⟨fun e ↦ (sourcePosition e,e.1.2), fun p ↦ ((p.1.1,p.2),p.1.2),fun _ ↦ rfl,fun _ ↦ rfl⟩
  endpoints.trans (((oldIndex order).prodCongr (Equiv.refl _)).trans finProdFinEquiv)

/-- Number of packed port bundles in one of the two classification arrays, also the offset
where the CD bundle array begins. -/
def numBundles (n a g : ℕ) := (n*(2^(J a)*2^g))*2^a

end CompressorRecords.BundleKeys

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan of the shrinking placement rows

The four input columns are looked up in the original greedy and incidence
directories. Their addresses can vary with the decoded base and arc. Every
visited old position receives four private-to-that-position output cells.
The only restriction on input placement is disjointness from the output
cells, so the scan can use directories produced by earlier passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- The four output columns start at public words 10 through 13. -/
def outAddr (p : Fin 14 → Word w) (t : Fin 4) (i : Word w) : ℕ :=
  (p (t.natAdd 10) + i).val

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word correctness of the shrinking owner computation

The native directory arithmetic is carried out modulo the machine word size. Only
the low-field XOR and the color-bit test need a nonwrapping intermediate. Addresses
of the four inputs are taken in the actual external memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM BurstRAM.PrivateRAM Compression

variable {w : ℕ}

/-- Encode a natural number as a machine word by reducing it modulo `2^w`. -/
abbrev word (w n : ℕ) : Word w := Fin.ofNat (2^w) n

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placement columns on the typed shrinking graph

The four output columns of the native old-position scan encode the owner, the
thickness bit, the assigned outgoing bundle and the bundle's target. The
indexed old positions include the tag, mask, slot label and residual lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM Compression PrimedStackRAM

variable {V : Type} {w a g n : ℕ}
variable (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin n)

/-- The fixed four columns as consumed by subsequent arc and preimage passes. -/
structure PlacementColumns (p : Fin 14 → Word w) (layout : Bool) (m : Memory w) : Prop where
  atSite : ∀ x : Shrink.Old V a g,
    let P := orderedDyadicPacking G order
    let i := word w (Shrink.oldNumber order x)
    ((m (outAddr p 0 i)).val, (m (outAddr p 1 i)).val,
      (m (outAddr p 2 i)).val, (m (outAddr p 3 i)).val) =
      (Shrink.packedNumber order (P.placement layout x), (decide (P.thick x)).toNat,
       Shrink.join a (Shrink.packedNumber order (P.assignedBundle x).1) (P.assignedBundle x).2.val,
       Shrink.packedNumber order (P.siteGraph.target (P.assignedBundle x)).1)

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRowRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing a compressor worker row from a live level header

A recipe is a finite straight-line word program. It may read a public word,
the current level pointer carried in persistent state, or external memory
through any computed address. Its assignments finish before it writes the
destination row, so its values describe the input memory even when a row
overlaps cells used to compute it. Two additional registers hold the output
cursor and the constant one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RowRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {r k g w : ℕ}

theorem store_cost (dest : Word w) (vs : List (Word w)) :
    (storeLog dest vs).length = 2*vs.length ∧ countProbes (storeLog dest vs) = vs.length := by
  induction vs generalizing dest with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hl,hp⟩ := ih (dest+1)
    simp [storeLog, countProbes, hl, hp, Nat.add_comm]
    omega

end CompressorRecords.RowRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPhaseRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling current-level formulas to native row planners

Expressions can read the level pointer, the five controller ports, and memory
at computed addresses. The compiler allocates disjoint output registers and
reuses a bounded scratch interval between formulas. Natural literals are
synthesized from their binary digits using word additions. Every read finishes
before the row writer installs its first field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe
open scoped Fin.CommRing

variable {w r g : ℕ}

theorem Expr.slots_pos (e : Expr) : 0 < e.slots := by induction e <;> simp_all [Expr.slots]

def run (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (ls : List (Assign r 5)) (rs : Regs w r) := (evaluate pub s m ls rs).2

theorem run_append (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (as bs : List (Assign r 5)) (rs : Regs w r) :
    run pub s m (as++bs) rs = run pub s m bs (run pub s m as rs) := by
  induction as generalizing rs with
  | nil => rfl
  | cons a as ih => exact ih _

theorem run_single (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (a : Assign r 5) (rs : Regs w r) :
    run pub s m [a] rs = Function.update rs a.dst (a.rhs.value pub s m rs) := rfl

theorem digits_keep (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (dst one : Fin r) (n : ℕ) (rs : Regs w r) (j : Fin r) (hj : j ≠ dst) :
    run pub s m (digits dst one n) rs j = rs j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [digits]
    by_cases hn : n = 0
    · simp [hn, run_single, Function.update_of_ne hj]
    · have hl := ih (n/2) (by omega)
      by_cases hb : n%2 = 0 <;> simp only [hn,hb,↓reduceIte,List.append_nil,run_append,run_single,Function.update_of_ne hj,hl]

theorem digits_value (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (dst one : Fin r) (ne : one ≠ dst) (n : ℕ) (rs : Regs w r) (ho : rs one = 1) :
    run pub s m (digits dst one n) rs dst = (n : Word w) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [digits]
    by_cases hn : n = 0
    · subst n; simp [run_single, RHS.value]
    have hv := ih (n/2) (by omega)
    have keep := digits_keep pub s m dst one (n/2) rs one ne
    by_cases hb : n%2 = 0
    · simp only [hn, hb, ↓reduceIte, List.append_nil, run_append, run_single, RHS.value, BinaryOp.eval,
        Function.update_self, hv]
      rw [← Nat.cast_add, show n/2+n/2 = n by omega]
    · simp only [hn, hb, ↓reduceIte, run_append, run_single, RHS.value, BinaryOp.eval, Function.update_self,
        Function.update_of_ne ne, hv, keep, ho]
      rw [← Nat.cast_add, ← Nat.cast_one (R := Word w), ← Nat.cast_add, show n/2+n/2+1 = n by omega]

theorem compile_keep (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) (e : Expr)
    (slot : ℕ → Fin r) (start : ℕ) (rs : Regs w r) (j : Fin r)
    (free : ∀ i, start ≤ i → i < start+e.slots → j ≠ slot i) :
    run pub s m (e.compile slot start) rs j = rs j := by
  induction e generalizing start rs with
  | lit n =>
    have h0 := free start le_rfl (by simp [Expr.slots])
    have h1 := free (start+1) (by omega) (by simp [Expr.slots])
    rw [Expr.compile, run_append, digits_keep _ _ _ _ _ _ _ _ h0, run_single, Function.update_of_ne h1]
  | state | publicWord _ =>
    simp [Expr.compile, run_single, Function.update_of_ne (free start le_rfl (by simp [Expr.slots]))]
  | load a ih =>
    have h0 := free start le_rfl (by have := a.slots_pos; simp [Expr.slots, this])
    simp [Expr.compile, run_append, run_single, Function.update_of_ne h0, ih start rs free]
  | binary op a b ha hb =>
    have fL : ∀ i, start ≤ i → i < start+a.slots → j ≠ slot i :=
      fun i lo hi ↦ free i lo (by change i < start+max a.slots (1+b.slots); omega)
    have fR : ∀ i, start+1 ≤ i → i < start+1+b.slots → j ≠ slot i :=
      fun i lo hi ↦ free i (by omega) (by change i < start+max a.slots (1+b.slots); omega)
    have h0 := fL start le_rfl (by have := a.slots_pos; omega)
    rw [Expr.compile, run_append, run_append, run_single, Function.update_of_ne h0, hb _ _ fR, ha _ _ fL]

theorem compile_value (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) (e : Expr)
    (slot : ℕ → Fin r) (cap start : ℕ) (rs : Regs w r)
    (room : start+e.slots ≤ cap) (inj : ∀ i < cap, ∀ j < cap, slot i = slot j → i = j) :
    run pub s m (e.compile slot start) rs (slot start) = e.eval pub s m := by
  induction e generalizing start rs with
  | lit n =>
    have span : start+2 ≤ cap := room
    have ne : slot (start+1) ≠ slot start := fun h ↦ by have := inj _ (by omega) _ (by omega) h; omega
    rw [Expr.compile, run_append]
    exact digits_value _ _ _ _ _ ne _ _ (by simp [run_single, RHS.value])
  | state | publicWord _ => simp [Expr.compile, run_single, Expr.eval, RHS.value]
  | load a ih =>
    simp [Expr.compile, run_append, run_single, Expr.eval, RHS.value, ih start rs room]
  | binary op a b ha hb =>
    have span : start+max a.slots (1+b.slots) ≤ cap := room
    have hL := ha start rs (by omega)
    let mid := run pub s m (a.compile slot start) rs
    have hR := hb (start+1) mid (by omega)
    have keep : run pub s m (b.compile slot (start+1)) mid (slot start) = mid (slot start) := by
      apply compile_keep
      intro i lo hi he
      have := inj start (by omega) i (by omega) he
      omega
    rw [Expr.compile, run_append, run_append, run_single, Function.update_self]
    change op.eval (run pub s m (b.compile slot (start+1)) mid (slot start))
      (run pub s m (b.compile slot (start+1)) mid (slot (start+1))) = _
    rw [keep, hR, show mid (slot start) = _ from hL]
    rfl

theorem slot_val (P : Phase g) {i : ℕ} (hi : i < P.scratch) : (P.slot i).val = g+4+i :=
  Nat.mod_eq_of_lt (by unfold Phase.registerCount; omega)

theorem room (P : Phase g) (i : Fin (g+4)) : (P.formulas i).slots ≤ P.scratch :=
  Finset.le_sup (f := fun j ↦ (P.formulas j).slots) (Finset.mem_univ i)

theorem emit_value (P : Phase g) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (rs : Regs w P.registerCount) (i j : Fin (g+4)) :
    run pub s m (P.emit i) rs (P.out j) =
      if i = j then (P.formulas i).eval pub s m else rs (P.out j) := by
  have enough := room P i
  rw [Phase.emit, run_append, run_single]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte, Function.update_self, RHS.value]
    apply compile_value _ _ _ _ _ P.scratch _ _ (by omega)
    intro x hx y hy he
    have eqn := congrArg Fin.val he
    rw [slot_val P hx,slot_val P hy] at eqn
    omega
  · have hne : P.out j ≠ P.out i := fun e ↦ hij (Fin.ext (congrArg (fun t : Fin P.registerCount ↦ t.val) e.symm))
    simp only [hij,↓reduceIte,Function.update_of_ne hne]
    apply compile_keep
    intro t _ h e
    have eqn := congrArg Fin.val e
    rw [slot_val P (by omega)] at eqn
    change j.val = g+4+t at eqn
    have := j.isLt
    omega

theorem emit_list (P : Phase g) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (rs : Regs w P.registerCount) (ls : List (Fin (g+4))) (j : Fin (g+4)) :
    run pub s m (ls.flatMap P.emit) rs (P.out j) =
      if j ∈ ls then (P.formulas j).eval pub s m else rs (P.out j) := by
  induction ls generalizing rs with
  | nil => simp [run,evaluate]
  | cons i ls ih =>
    rw [List.flatMap_cons, run_append, ih, emit_value]
    by_cases e : i = j
    · subst i; simp
    · by_cases h : j ∈ ls <;> simp [h,e,Ne.symm e]

/-- Read the machine word at offset `i` from the level header pointed to by the persistent
state. -/
def headerCell (m : Memory w) (s : Word w) (i : ℕ) := m (s+(i : Word w)).val

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorHeads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the pointer words of a compressor level

After the scalar publisher has installed the current base count, degree and
lane count, a fixed burst writes the six incidence column heads and the heads
of all fixed-width record tables. The current row count comes from the current
header. The rectangular table capacity comes from the initial header, whose
base count times lane count gives the initial number of positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorHeads

open BurstRAM BurstRAM.PrivateRAM DescriptorSpace PhaseRecipe
open scoped Fin.CommRing

variable {w : ℕ}

/-- The three live scalar cells shared with the scalar publisher. -/
structure CountsAt (base : Word w) (m : Memory w) (V D lanes : ℕ) : Prop where
  vertices : m base.val = (V : Word w)
  degree : m (base + 1).val = (D : Word w)
  replicas : m (base + 2).val = (lanes : Word w)

end CompressorRecords.DescriptorHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionBoundedBind
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of bounded compressor histories

When each branch of one compressor execution continues with a second execution,
the records of the combined execution consist of the original records of both
stages. Uniform local bounds are preserved and the selected chain lengths add.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel

variable {R : Type*} [CommSemiring R] {a b g n b' n' : ℕ} {X : State a g}

/-- A bound on a single pass may be enlarged without changing any records. -/
theorem StatePass.bounded_mono (p : StatePass R X b n) (rec : p.Records) {C D : ℕ}
    (hCD : C ≤ D) (h : p.Bounded rec C) : p.Bounded rec D := by
  intro i
  obtain ⟨hcount, hwidth, hnext⟩ := h i
  exact ⟨fun v ↦ (hcount v).trans hCD, hwidth.trans (Nat.mul_le_mul_right _ hCD), hnext⟩

namespace StateExecution

/-- Enlarge the uniform bound throughout an execution tree. -/
theorem bounded_mono (E : StateExecution R b n X) (rec : E.Records) {C D : ℕ}
    (hCD : C ≤ D) (h : E.Bounded C rec) : E.Bounded D rec := by
  induction E with
  | done => trivial
  | more p tail ih => exact ⟨p.bounded_mono rec.1 hCD h.1, fun i ↦ ih i (rec.2 i) (h.2 i)⟩

/-- Append the actual continuation records at each leaf of an execution. -/
def bindRecords {a g : ℕ} {X : State a g} (E : StateExecution R b n X)
    : (f : (z : E.Choices) → StateExecution R b' n' (E.finalState z)) →
      E.Records → ((z : E.Choices) → (f z).Records) → (E.bind f).Records :=
  match E with
  | .done _ => fun _ _ after ↦ after ()
  | .more _ tail => fun f rec after ↦ (rec.1, fun i ↦ (tail i).bindRecords
      (fun z ↦ f ⟨i, z⟩) (rec.2 i) (fun z ↦ after ⟨i, z⟩))

/-- A common bound on all elementary passes holds on every combined branch. -/
theorem bounded_bindRecords (E : StateExecution R b n X)
    (f : (z : E.Choices) → StateExecution R b' n' (E.finalState z))
    (rec : E.Records) (after : ∀ z, (f z).Records) {C : ℕ}
    (hE : E.Bounded C rec) (hAfter : ∀ z, (f z).Bounded C (after z)) :
    (E.bind f).Bounded C (E.bindRecords f rec after) := by
  induction E with
  | done => exact hAfter ()
  | more p tail ih =>
    exact ⟨hE.1, fun i ↦ ih i (fun z ↦ f ⟨i, z⟩) (rec.2 i) (fun z ↦ after ⟨i, z⟩)
      (hE.2 i) (fun z ↦ hAfter ⟨i, z⟩)⟩

/-- Passing through one kernel adds one to the selected continuation length. -/
theorem length_more {c r : ℕ} (p : StatePass R X c r)
    (tail : ∀ i, StateExecution R b n (p.next i))
    (rec : (.more p tail : StateExecution R b n X).Records)
    (z : (.more p tail : StateExecution R b n X).Choices) :
    ((.more p tail : StateExecution R b n X).termChain rec z).length =
      ((tail z.1).termChain (rec.2 z.1) z.2).length + 1 := by
  exact congrArg (· + 1) (length_cast (p.output_eq z.1) _)

/-- Each selected chain has the sum of the lengths of its actual prefix and suffix. -/
theorem exists_length_bindRecords (E : StateExecution R b n X)
    (f : (z : E.Choices) → StateExecution R b' n' (E.finalState z))
    (rec : E.Records) (after : ∀ z, (f z).Records) (w : (E.bind f).Choices) :
    ∃ (z : E.Choices) (y : (f z).Choices),
      ((E.bind f).termChain (E.bindRecords f rec after) w).length =
        (E.termChain rec z).length + ((f z).termChain (after z) y).length := by
  induction E with
  | done => exact ⟨(), w, (Nat.zero_add _).symm⟩
  | more p tail ih =>
    obtain ⟨z, y, h⟩ := ih w.1 (fun z ↦ f ⟨w.1,z⟩) (rec.2 w.1) (fun z ↦ after ⟨w.1,z⟩) w.2
    refine ⟨⟨w.1,z⟩, y, ?_⟩
    refine (length_more p (fun i ↦ (tail i).bind (fun z ↦ f ⟨i,z⟩))
      ((more p tail).bindRecords f rec after) w).trans ?_
    refine (congrArg (· + 1) h).trans ((Nat.add_right_comm _ _ 1).trans ?_)
    exact congrArg (· + _) (length_more p tail rec ⟨w.1, z⟩).symm

/-- Uniform bounds on the lengths of the two stages add after dependent continuation. -/
theorem length_bindRecords_le (E : StateExecution R b n X)
    (f : (z : E.Choices) → StateExecution R b' n' (E.finalState z))
    (rec : E.Records) (after : ∀ z, (f z).Records) {m₁ m₂ : ℕ}
    (hE : ∀ z, (E.termChain rec z).length ≤ m₁)
    (hAfter : ∀ z y, ((f z).termChain (after z) y).length ≤ m₂)
    (w : (E.bind f).Choices) :
    ((E.bind f).termChain (E.bindRecords f rec after) w).length ≤ m₁ + m₂ := by
  obtain ⟨z, y, h⟩ := E.exists_length_bindRecords f rec after w
  exact h.trans_le (Nat.add_le_add (hE z) (hAfter z y))

end StateExecution
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionProcedureHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local history bounds of exact compressor procedures

The bounds refer to the records attached to each term in the actual execution
tree. Sequential procedures retain both sets of records, including the records
of the continuation selected by each branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Procedure

open NetworkKernel

variable {R : Type*} [CommSemiring R] {a b k κ : ℕ} {μ : ℝ}

/-- Uniform local record and branch length bounds for every execution of a procedure. -/
structure RecordBounds (P : Procedure R a b k κ μ) (C steps : ℕ) where
  /-- The local records for the whole execution tree of each input, used to bound each pass and
  the length of every selected branch. -/
  records : ∀ g n h X, (P.run g n h X).Records
  bounded : ∀ g n h X, (P.run g n h X).Bounded C (records g n h X)
  length_le : ∀ g n h X z, ((P.run g n h X).termChain (records g n h X) z).length ≤ steps

namespace RecordBounds

variable {P : Procedure R a b k κ μ} {C D m n : ℕ}

/-- Enlarge both bounds while keeping the same records. -/
def mono (B : P.RecordBounds C m) (hC : C ≤ D) (hm : m ≤ n) : P.RecordBounds D n where
  records := B.records
  bounded g l h X := (P.run g l h X).bounded_mono _ hC (B.bounded g l h X)
  length_le g l h X z := (B.length_le g l h X z).trans hm

/-- The empty schedule has an empty history and depth zero. -/
def id (R : Type*) [CommSemiring R] (a C : ℕ) : (Procedure.id R a).RecordBounds C 0 where
  records g l h X := by
    have hl : l = g := h.trans (Nat.zero_add g)
    subst g
    exact PUnit.unit
  bounded g l h X := by
    have hl : l = g := h.trans (Nat.zero_add g)
    subst g
    trivial
  length_le g l h X z := by
    have hl : l = g := h.trans (Nat.zero_add g)
    subst g
    exact Nat.zero_le 0

/-- Concatenate the two actual execution records. The largest elementary
bound applies throughout, and the two uniform branch lengths add. -/
def seq {d k' κ' : ℕ} {ν : ℝ} {Q : Procedure R b d k' κ' ν}
    (B : P.RecordBounds C m) (B' : Q.RecordBounds D n) :
    (P.seq Q).RecordBounds (max C D) (m + n) where
  records g l h X :=
    let E := P.run (k' + g) l (h.trans (Nat.add_assoc k k' g)) X
    E.bindRecords (fun z => Q.run g (k' + g) rfl (E.finalState z))
      (B.records _ _ _ X) (fun z => B'.records _ _ _ (E.finalState z))
  bounded g l h X := by
    let E := P.run (k' + g) l (h.trans (Nat.add_assoc k k' g)) X
    apply E.bounded_bindRecords
    · exact E.bounded_mono _ (le_max_left _ _) (B.bounded _ _ _ X)
    · intro z
      exact (Q.run _ _ _ (E.finalState z)).bounded_mono _ (le_max_right _ _)
        (B'.bounded _ _ _ (E.finalState z))
  length_le g l h X z := by
    let E := P.run (k' + g) l (h.trans (Nat.add_assoc k k' g)) X
    exact E.length_bindRecords_le _ _ _ (B.length_le _ _ _ X)
      (fun y => B'.length_le _ _ _ (E.finalState y)) z

section SinglePass

variable {A : ℝ} (hκ : 0 < κ) (hμ : 0 ≤ μ) (hA : 0 ≤ A)
  (f : ∀ g (X : State a (k + g)), StatePass R X b g)
  (hcount : ∀ g X (i : (f g X).step.Choice), X.positions = κ * ((f g X).next i).positions)
  (henergy : ∀ g X (i : (f g X).step.Choice),
    ((f g X).next i).energy ≤ μ * X.energy + A * (X.positions : ℝ) ^ 2)

/-- Every branch of a procedure created from one pass has depth exactly one. -/
theorem ofPass_length (g l : ℕ) (h : l = k + g) (X : State a l)
    (rec : ((Procedure.ofPass hκ hμ hA f hcount henergy).run g l h X).Records)
    (z : ((Procedure.ofPass hκ hμ hA f hcount henergy).run g l h X).Choices) :
    (((Procedure.ofPass hκ hμ hA f hcount henergy).run g l h X).termChain rec z).length = 1 := by
  subst l
  exact (StateExecution.length_more (f g X) (fun i => .done ((f g X).next i)) rec z)

/-- Lift the supplied records and elementary bound of a single pass to the
whole procedure. Each selected history contains exactly that pass. -/
def ofPass (rec : ∀ g X, (f g X).Records) (hrec : ∀ g X, (f g X).Bounded (rec g X) C) :
    (Procedure.ofPass hκ hμ hA f hcount henergy).RecordBounds C 1 where
  records g l h X := by
    subst l
    exact (rec g X, fun _ => PUnit.unit)
  bounded g l h X := by
    subst l
    exact ⟨hrec g X, fun _ => trivial⟩
  length_le g l h X z := (ofPass_length hκ hμ hA f hcount henergy g l h X _ z).le

end SinglePass
end RecordBounds
end Compression.Procedure

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionBlockHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local records for one compression block

The record list at each site comes from the actual shrinking or refresh
kernel. Composition follows the same indexed schedule as the energy and
position estimates. A maximum over the finitely many substep constants
bounds every local record, and each branch takes at most one step per
shrinking degree followed by one refresh.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {R : Type*} [CommSemiring R]

/-- Transport the chosen records along equal presentations of a procedure's
degrees, lane length, divisor and energy coefficient. -/
def Procedure.RecordBounds.reindex {a b k p a' b' k' p' C s : ℕ} {μ μ' : ℝ}
    {P : Procedure R a b k p μ} (B : P.RecordBounds C s)
    {ha : a = a'} {hb : b = b'} {hk : k = k'} {hp : p = p'} {hμ : μ = μ'} :
    (P.reindex ha hb hk hp hμ).RecordBounds C s := by
  subst a' b' k' p' μ'
  exact B

namespace BlockSchedule

variable {k : Type*} [Field k] (S : BlockSchedule k)

noncomputable def prefixRecordBounds {C : ℕ} (shrink : S.ShrinkProcedures R)
    (hs : ∀ i : Fin S.steps, (shrink i).RecordBounds C 1) (j : ℕ) (hj : j ≤ S.steps) :
    (S.shrinkPrefix shrink j hj).RecordBounds C j :=
  match j with
  | 0 => by
    rw [shrinkPrefix]
    exact (Procedure.RecordBounds.id R _ C).reindex
  | j + 1 => by
    rw [shrinkPrefix]
    apply Procedure.RecordBounds.reindex
    apply Procedure.RecordBounds.mono _ (max_le (le_refl C) (le_refl C)) le_rfl
    exact (prefixRecordBounds shrink hs j (by omega)).seq (hs ⟨j, hj⟩).reindex

/-- The bound records the actual kernels passed into `assembleBlock` and
is independent of the network order, widths, and chosen execution path. -/
noncomputable def assembleBlockRecords (shrink : S.ShrinkProcedures R)
    (refresh : S.RefreshProcedure R) {C : Fin S.steps → ℕ} {D : ℕ}
    (hs : ∀ i : Fin S.steps, (shrink i).RecordBounds (C i) 1) (hr : refresh.RecordBounds D 1) :
    (S.assembleBlock shrink refresh).RecordBounds (max (Finset.univ.sup C) D) (S.steps + 1) := by
  unfold assembleBlock
  apply Procedure.RecordBounds.reindex
  apply Procedure.RecordBounds.seq _ hr
  apply Procedure.RecordBounds.reindex
  exact S.prefixRecordBounds shrink (fun i ↦ (hs i).mono (Finset.le_sup (Finset.mem_univ i)) le_rfl)
    S.steps le_rfl

end BlockSchedule
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionPowerHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.Procedure.error_reindex _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local records throughout a repeated compressor block

The term chosen in each substep determines the network for the next substep.
Append the actual local records along this branch-dependent execution. The
fixed per-block bound on substeps then gives the exponential bounds on local
field lengths and occurrences in Theorem 7.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Procedure

variable {R : Type*} [CommSemiring R] {a k κ C s : ℕ} {μ : ℝ} {P : Procedure R a a k κ μ}

/-- Keep the records supplied by the same procedure on each branch. -/
noncomputable def repeatRecords (B : P.RecordBounds C s) (g : ℕ) :
    (T n : ℕ) → (h : n = T * k + g) → (X : State a n) → (P.repeatExecution g T n h X).Records
  | 0, n, h, X => by
    have hn : n = g := by simpa using h
    subst g
    exact PUnit.unit
  | t + 1, n, h, X =>
    let h₀ : n = k + (t * k + g) := by rw [h, Nat.succ_mul]; omega
    let E := P.run (t * k + g) n h₀ X
    E.bindRecords (fun z => P.repeatExecution g t (t * k + g) rfl (E.finalState z))
      (B.records _ _ h₀ X) fun z => repeatRecords B g t (t * k + g) rfl (E.finalState z)

/-- Bounds for every elementary record remain uniform. A repeated execution
contains at most `s*T` substeps on any branch. -/
theorem repeat_recordBounds (B : P.RecordBounds C s) (g T n : ℕ) (h : n = T * k + g)
    (X : State a n) :
    let E := P.repeatExecution g T n h X
    let data := repeatRecords B g T n h X
    E.Bounded C data ∧ ∀ z, (E.termChain data z).length ≤ s * T := by
  induction T generalizing n with
  | zero =>
    have hn : n = g := by simpa using h
    subst g
    exact ⟨trivial, fun _ => Nat.zero_le _⟩
  | succ t ih =>
    let h₀ : n = k + (t * k + g) := by rw [h, Nat.succ_mul]; omega
    let E := P.run (t * k + g) n h₀ X
    let f := fun z : E.Choices => P.repeatExecution g t (t * k + g) rfl (E.finalState z)
    let r := B.records _ _ h₀ X
    let r' := fun z : E.Choices => repeatRecords B g t (t * k + g) rfl (E.finalState z)
    have hb z := ih (t * k + g) rfl (E.finalState z)
    refine ⟨E.bounded_bindRecords f r r' (B.bounded _ _ h₀ X) (fun z => (hb z).1), fun z => ?_⟩
    have hl := E.length_bindRecords_le f r r' (B.length_le _ _ h₀ X) (fun z => (hb z).2) z
    change ((E.bind f).termChain (E.bindRecords f r r') z).length ≤ s * (t + 1)
    exact hl.trans_eq (by rw [Nat.mul_succ, Nat.add_comm])

end Compression.Procedure

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StatePassHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.NetworkKernel.History.branchChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.NetworkKernel.Term.pushChoice_exponents _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field records for the actual slots of a compression pass

At each output site, keep the local motif records, both half-fields of every
placed old vertex in every slot, and the new site's incoming and outgoing fields.
Outgoing fields in these records cover the entire output width profile.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel
open scoped Classical

variable {a b g n : ℕ}

variable {R : Type*} [CommSemiring R] {X : State a g}

namespace StatePass

/-- Identify the term's output site with its site in the new lifted state. -/
def outputSite (p : StatePass R X b n) (i : p.step.Choice) :
    (p.step.term i).output.Site ≃ (p.next i).network.Site :=
  Equiv.cast (congrArg Network.Site (p.output_eq i))

/-- Include all old and new slot fields alongside the motif's local entries. -/
noncomputable def slotRecords (p : StatePass R X b n) (extra : p.Records) : p.Records := fun i v =>
  { Field := (extra i v).Field ⊕ (((p.step.term i).Preimage v × (Bool × Fin (2 ^ a))) ⊕
        (Bool × Fin (2 ^ b)))
    fieldFintype := inferInstance
    width := Sum.elim (extra i v).width (Sum.elim
      (fun x => X.halfWidth x.1.val x.2.1 x.2.2)
      (fun x => (p.next i).halfWidth (p.outputSite i v) x.1 x.2))
    Map := (extra i v).Map
    mapFintype := inferInstance
    degree := (extra i v).degree }

set_option backward.isDefEq.respectTransparency false in
theorem slotRecords_count (p : StatePass R X b n) (extra : p.Records) (i : p.step.Choice)
    (v : (p.step.term i).output.Site) :
    (p.slotRecords extra i v).count = (extra i v).count +
      Fintype.card ((p.step.term i).Preimage v) * (2 * 2 ^ a) + 2 * 2 ^ b := by
  simp [SiteRecords.count, slotRecords, Fintype.card_sum, Fintype.card_prod, Nat.add_assoc]

/-- One constant bounds the substep even when the old graph, widths, placements,
and selected terms vary. The extra records describe the local motif computations. -/
theorem slotRecords_bounded (p : StatePass R X b n) (extra : p.Records) (A D E : ℕ) (hE : 1 ≤ E)
    (hpre : ∀ i v, Fintype.card ((p.step.term i).Preimage v) ≤ A)
    (hcount : ∀ i v, (extra i v).count ≤ D)
    (hextra : ∀ i v, (extra i v).largest ≤ E * (X.maxWireWidth + 1))
    (hnext : ∀ i e, (p.next i).width e ≤ E * (X.maxWireWidth + 1)) :
    p.Bounded (p.slotRecords extra) (max (D + A * (2 * 2 ^ a) + 2 * 2 ^ b + A) (E + 1)) := by
  intro i
  refine ⟨fun v => ?_, ?_, ?_⟩
  · rw [slotRecords_count]
    apply le_trans _ (le_max_left _ _)
    gcongr <;> first | exact hpre i v | exact hcount i v
  · have hb : TermChain.largest (p.slotRecords extra i) ≤ E * (X.maxWireWidth + 1) := by
      apply Finset.sup_le
      intro v _
      apply max_le
      · apply Finset.sup_le
        rintro (e | (e | e)) _
        · exact ((extra i v).width_le_largest e).trans (hextra i v)
        · exact (X.halfWidth_le_max _ _ _).trans (by nlinarith [Nat.zero_le X.maxWireWidth])
        · exact hnext i _
      · apply Finset.sup_le
        intro j _
        exact ((extra i v).degree_le_largest j).trans (hextra i v)
    calc
      _ ≤ E * (X.maxWireWidth + 1) + 1 := Nat.succ_le_succ hb
      _ ≤ (E + 1) * (X.maxWireWidth + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)
  · apply Finset.sup_le
    rintro ⟨⟨x,j⟩, lane⟩ _
    let v := (p.outputSite i).symm (x, lane)
    have h := (p.slotRecords extra i v).width_le_largest (.inr (.inr (false,j)))
    change (p.next i).halfWidth (p.outputSite i v) false j ≤ _ at h
    rw [show p.outputSite i v = (x,lane) from (p.outputSite i).apply_symm_apply _] at h
    exact h.trans (Finset.le_sup (f := fun u => (p.slotRecords extra i u).largest) (Finset.mem_univ v))

end StatePass
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RefreshHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.NetworkKernel.History.branchChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.Term.pushChoice_exponents _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local records of a degree refresh

Each physical port keeps exactly one old vertex. Its kernel checks the two
diagonal segment equalities and evaluates one expander-motif entry. The demand
arguments read the old half-wires and the two lists of external segments. The
supply arguments use the two directions of the inner expander slots. The
remaining slot fields, including the external and padding wires, are recorded
by the common pass constructor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Refresh

open NetworkKernel SpectralGeometry DegreeRefresh MotifConversion
open scoped Classical

variable {a g a₀ dH : ℕ} {k : Type*} [Field k] {K K' : ℝ}
variable (X : State a (a + g)) (P : RegularArcGraph (Fin (2 ^ a)) dH) (hdH : 0 < dH)
  (hconn : (arcSupportGraph P.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply P hdH hconn) (2 ^ a₀) K K')
  (hD : 1 < 2 ^ a) (hd : dH + 1 ≤ 2 ^ a₀)
variable {R : Type*} [CommRing R] (κ : (parameterData F).Entry → R) (hκ : (parameterData F).IsSolution κ)

/-- Identify old sites with physical ports in the dyadic refresh. -/
def placedPort : X.network.Site ≃ (X.Base × Fin (2 ^ a)) × BitWord g :=
  ((Equiv.refl X.Base).prodCongr (splitBitWord a g).toEquiv).trans (refreshPositions (bitWordFinEquiv a))

/-- The actual outgoing and incoming segment widths at the indicated port. -/
def segmentWidth (s : X.Base × BitWord g) (j : Fin (2 ^ a)) (dir : Bool) (l : Fin (2 ^ a)) : ℕ :=
  let arc := ((s, j), l)
  groupedWidths (bitWordFinEquiv a) (splitWidths X)
    (if dir then (oldPortMatching (splitSlots X) (bitWordFinEquiv a)).symm arc else arc)

/-- Local views used by the refresh map. `Fin 3` distinguishes the motif map
from the two diagonal equality checks, whose scalar degree is zero. -/
noncomputable def refreshLocalRecords :
    (dyadicRefreshPass X P hdH hconn F hD hd κ hκ).Records := fun choice v =>
  let s := (v.1.1, v.2)
  { Map := Fin 3
    mapFintype := inferInstance
    degree j := if j = 0 then repetitions F (blockDemandWidths (splitSlots X)
        (bitWordFinEquiv a) (splitWidths X) s) else 0
    Field := (Bool × Fin (2 ^ a)) ⊕ ((Bool × Fin (2 ^ a)) ⊕ (Bool × Fin dH))
    fieldFintype := inferInstance
    width := Sum.elim (fun j => segmentWidth X s v.1.2 j.1 j.2) (Sum.elim
      (fun j => X.halfWidth ((placedPort X).symm v) j.1 j.2)
      (fun j => (dyadicRefreshNext X P hdH hconn F hD hd choice).halfWidth v j.1
        (refreshSlots hd (.inr (.inl j.2))))) }

set_option backward.isDefEq.respectTransparency false in
theorem refreshLocalRecords_count (choice : DyadicRefreshChoice X P hdH hconn F)
    (v : (X.Base × Fin (2 ^ a)) × BitWord g) :
    (refreshLocalRecords X P hdH hconn F hD hd κ hκ choice v).count = refreshExtraCount a dH := by
  simp [refreshLocalRecords, SiteRecords.count, refreshExtraCount, Fintype.card_sum, Fintype.card_prod]
  ring

theorem refreshNext_width_bound (hK' : 0 ≤ K') (choice : DyadicRefreshChoice X P hdH hconn F)
    (e : ((X.Base × Fin (2 ^ a)) × Fin (2 ^ a₀)) × BitWord g) :
    (dyadicRefreshNext X P hdH hconn F hD hd choice).width e ≤
      refreshLengthConstant P hdH hconn F * (X.maxWireWidth + 1) := by
  have hh := dyadicRefreshNext_width X P hdH hconn F hD hd hK' choice X.width_le_maxWireWidth e
  let U := max ((2 ^ a : ℕ) : ℝ) (Real.sqrt ((((2 ^ a : ℕ) : ℝ) / (2 ^ a₀ : ℕ)) *
    (K' * Fintype.card (Tie (2 ^ a)) + max 0 F.energyConstant)))
  have hu : U ≤ (refreshLengthConstant P hdH hconn F : ℝ) :=
    (Nat.le_ceil U).trans (Nat.cast_le.mpr ((le_max_right ..).trans (le_max_right ..)))
  exact_mod_cast hh.trans (mul_le_mul_of_nonneg_right hu (by positivity))

/-- The placement is a bijection even when it is viewed in the term's own output coordinates. -/
theorem refreshPreimage_card (choice : DyadicRefreshChoice X P hdH hconn F)
    (v : (X.Base × Fin (2 ^ a)) × BitWord g) :
    Fintype.card (((dyadicRefreshPass X P hdH hconn F hD hd κ hκ).step.term choice).Preimage v) = 1 := by
  let e := placedPort X
  let equiv : (((dyadicRefreshPass X P hdH hconn F hD hd κ hκ).step.term choice).Preimage v) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨e.symm v, (e.apply_symm_apply v).symm⟩
      left_inv := fun u => Subtype.ext (by
        have h : v = e u.val := u.prop
        exact e.symm_apply_eq.mpr h)
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr equiv

/-- The chosen layout and every local field and monomial-degree descriptor
satisfy the one-step bound with constants independent of the lanes and old widths. -/
theorem refreshPass_records_bounded (hK' : 0 ≤ K') :
    let pass := dyadicRefreshPass X P hdH hconn F hD hd κ hκ
    let extra := refreshLocalRecords X P hdH hconn F hD hd κ hκ
    pass.Bounded (pass.slotRecords extra)
      (max (refreshExtraCount a dH + 1 * (2 * 2 ^ a) + 2 * 2 ^ a₀ + 1)
        (refreshLengthConstant P hdH hconn F + 1)) := by
  let E := refreshLengthConstant P hdH hconn F
  have hE : 1 ≤ E := le_max_left _ _
  have hW : X.maxWireWidth ≤ E * (X.maxWireWidth + 1) := by nlinarith [Nat.zero_le X.maxWireWidth]
  apply StatePass.slotRecords_bounded _ _ 1 (refreshExtraCount a dH) E hE
  · exact fun i v => (refreshPreimage_card X P hdH hconn F hD hd κ hκ i v).le
  · exact fun i v => (refreshLocalRecords_count X P hdH hconn F hD hd κ hκ i v).le
  · intro i v
    apply max_le
    · apply Finset.sup_le
      rintro (j | (j | j)) _
      · exact (X.width_le_maxWireWidth _).trans hW
      · exact (X.halfWidth_le_max _ _ _).trans hW
      · exact refreshNext_width_bound X P hdH hconn F hD hd hK' i _
    · apply Finset.sup_le
      intro j _
      change Fin 3 at j
      change (if j = 0 then repetitions F _ else 0) ≤ _
      split_ifs
      · have ht : Fintype.card (Tie (2 ^ a)) ≤ E := (le_max_left ..).trans (le_max_right ..)
        refine (term_repetitions_le F _ (W := X.maxWireWidth) ?_).trans (Nat.mul_le_mul ht (by omega))
        intro tie
        unfold blockDemandWidths internalWidth
        split_ifs <;> exact X.width_le_maxWireWidth _
      · exact Nat.zero_le _
  · exact refreshNext_width_bound X P hdH hconn F hD hd hK'

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RefreshProcedureRecords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform record bounds for the scheduled expander refresh

The actual refresh in a compression block has one substep. Its local resource
constant depends only on the chosen degrees, expander and fixed motif template.
It can therefore be fixed before specializing the parameter values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.BlockSchedule.Templates

open MotifConversion Refresh DegreeRefresh

variable {k : Type*} [Field k] {S : BlockSchedule k} (B : S.Templates)

variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)

/-- All branches of the scheduled refresh retain the actual port records and satisfy
one bound, independent of the specialization ring, lane count and input widths. -/
noncomputable def refreshProcedureRecords :
    (B.refreshProcedure f hf).RecordBounds B.refreshRecordConstant 1 := by
  let hdH := Nat.two_pow_pos S.expanderExponent
  let conn := (S.port_bound.connected_and_pos S.port_order).1
  let hd := S.degree_bounds.2
  let hk := ((B.solution_iff f).mp hf).2
  unfold refreshProcedure
  refine Procedure.RecordBounds.ofPass _ _ _ _ _ _ (fun _ X =>
    let pass := dyadicRefreshPass X S.graph hdH conn B.refresh S.port_order hd (f ∘ Sum.inr) hk
    pass.slotRecords (refreshLocalRecords X S.graph hdH conn B.refresh S.port_order hd (f ∘ Sum.inr) hk)) ?_
  intro g X
  exact refreshPass_records_bounded X S.graph hdH conn B.refresh S.port_order hd (f ∘ Sum.inr) hk
    (by linarith [S.portComparison_pos])

end Compression.BlockSchedule.Templates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkFieldBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Widths and local map descriptions in the shrinking step

With a fixed six-party conversion block, every supply width (including its
selectors), outer coordinate, and matrix-entry degree is linear in the
maximum old width plus one. At each packed site each of the six parties has
exactly `dQ` resident maps and each of the four absorbed types has `dQ`
resident fields. The resulting local bounds depend only on the block and
degree, allowing different widths and different selections on every lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open WireTensor MotifGrid MotifBlocks MotifConversion MotifSelector MotifDemandPadding
open SurvivingSlots

namespace ShrinkMotif

variable {k : Type*} [Field k] {H' : ℝ}
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')

theorem linear_field_bounds (W : ℕ) (u : Bool → ℕ) (hu : ∀ e, u e ≤ W) :
    repetitions B u ≤ fieldFactor B * (W + 1) ∧ ∀ v ∈ outerIndices B u, ∀ e,
      v e ≤ fieldFactor B * (W + 1) ∧ supplyWidths B u v e ≤ fieldFactor B * (W + 1) := by
  let A := (linear_index_bound B supplyMass_pos).choose
  obtain ⟨hr,hv⟩ := (linear_index_bound B supplyMass_pos).choose_spec W u hu
  have hA : A * (W + 1) ≤ fieldFactor B * (W + 1) := by
    unfold fieldFactor
    apply Nat.mul_le_mul_right
    exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨hr.trans hA, fun v hm e ↦ ⟨(hv v hm e).trans hA, ?_⟩⟩
  calc
    supplyWidths B u v e ≤ A * (W + 1) + (A * (W + 1)) * B.selectorBits :=
      Nat.add_le_add (hv v hm e) (Nat.mul_le_mul_right _ hr)
    _ = fieldFactor B * (W + 1) := by change _ = (A * (1 + B.selectorBits)) * _; ring

end ShrinkMotif

namespace PackingData

open ShrinkMotif

variable {V H Tag L : Type} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c) (hc : 2 ≤ c) (hd : 0 < d)
variable (number : P.BundleNumbering) (w : Arc V H Tag L d c → ℕ) {W : ℕ}
variable (hw : ∀ a, w a ≤ W)

include hc hd hw

variable {k : Type*} [Field k] {H' : ℝ}
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')

omit hc hd hw

include hc hd hw

omit hd hw

theorem card_placed_roles {T : Type} [Fintype T] (l : Bool) (pick : T → PackedRole)
    (s : (V × Tag) × L) :
    Fintype.card {x : P.Motif × T // packedSiteEquiv (P.survivingRole l (pick x.2) x.1) = s} =
      Fintype.card T * (d * pieceCount d c) := by
  classical
  let e : {x : P.Motif × T // packedSiteEquiv (P.survivingRole l (pick x.2) x.1) = s} ≃
      Σ t : T, {m : P.Motif // P.survivingRole l (pick t) m = packedSiteEquiv.symm s} := {
    toFun x := ⟨x.1.2,x.1.1, packedSiteEquiv.injective (x.2.trans
      (packedSiteEquiv.apply_symm_apply s).symm)⟩
    invFun z := ⟨(z.2.1,z.1), by rw [z.2.2, Equiv.apply_symm_apply]⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have count (r : PackedRole) : Fintype.card {m : P.Motif //
      P.survivingRole l r m = packedSiteEquiv.symm s} = d * pieceCount d c := by
    cases r with
    | a => exact P.card_roleA hc _
    | b => exact P.card_roleB hc _
    | d => exact P.card_roleD hc l _
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [count]

/-- The resident map records include a separate occurrence of each party,
even when several parties of one motif are assigned to the same site. -/
theorem card_shrinkPartySite (l : Bool) (s : (V × Tag) × L) :
    Fintype.card {x : P.Motif × Fin 6 // P.shrinkPartySite l x.1 x.2 = s} =
      6 * (d * pieceCount d c) := by
  exact (Fintype.card_congr (Equiv.refl _)).trans
    ((P.card_placed_roles hc l (partyRole l) s).trans (by rw [Fintype.card_fin]))

/-- Every absorbed wire is recorded at its common owner exactly once. -/
theorem card_shrinkInternalOwner (l : Bool) (s : (V × Tag) × L) :
    Fintype.card {e : P.Motif × Fin 4 // P.shrinkInternalOwner l e = s} =
      4 * (d * pieceCount d c) := by
  exact (Fintype.card_congr (Equiv.refl _)).trans
    ((P.card_placed_roles hc l (internalRole l) s).trans (by rw [Fintype.card_fin]))

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resident map and field occurrences for shrinking histories

At a new site of §7.2 the four absorbed types contribute shared local
fields. The six-party maps resident there have their own incident demand
and supply words. Each map's degree is bounded by its number of base
copies. These records accompany the old and new actual slots of the
substep in the recursive histories of Theorem 7.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open NetworkKernel WireTensor MotifGrid MotifBlocks MotifConversion ShrinkMotif
open SurvivingSlots

variable {V H Tag L : Type} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c) (number : P.BundleNumbering) (w : Arc V H Tag L d c → ℕ)
variable {k : Type*} [Field k] {H' : ℝ}
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')
variable (sel : ∀ m, P.ShrinkChoice number w B m) (l : Bool) (s : (V × Tag) × L)

/-- A site has `6dQ` local maps, `4dQ` absorbed fields, and at most ten
argument fields per resident map. -/
theorem shrinkSiteRecords_count_le (hc : 2 ≤ c) :
    (P.shrinkSiteRecords number w B sel l s).count ≤
      1 + 6 * (d * pieceCount d c) + 4 * (d * pieceCount d c) + 6 * (d * pieceCount d c) * 10 := by
  let M := P.ResidentMap l s
  have hM : Fintype.card M = 6 * (d * pieceCount d c) := P.card_shrinkPartySite hc l s
  have hA : Fintype.card (P.ResidentArgument l s) ≤ Fintype.card (M × (Bool ⊕ Bool × Fin 4)) :=
    Fintype.card_subtype_le _
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, hM] at hA
  change 1 + Fintype.card M +
    Fintype.card ({e : P.Motif × Fin 4 // P.shrinkInternalOwner l e = s} ⊕
      P.ResidentArgument l s) ≤ _
  rw [hM, Fintype.card_sum, P.card_shrinkInternalOwner hc]
  omega

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStateHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# History bounds for the actual dyadic shrinking pass

For each admissible selection the records contain its resident maps,
absorbed fields and map arguments together with all old and new half-wire
fields. The bound for this substep depends only on the two degree exponents
and the fixed conversion block. It applies uniformly at every packed site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.State

open NetworkKernel MotifBlocks MotifGrid MotifConversion PackingData ShrinkMotif ShrinkEnergy

variable {a b g : ℕ} {δ factor : ℝ} (X : State a (packingLaneBits a g))
variable {k : Type*} [Field k]
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable {R : Type*} [CommRing R] (κ : (parameterData B).Entry → R)
variable (hκ : (parameterData B).IsSolution κ)
variable (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ)

open Classical in
/-- Records of the selected six-party kernels before adding the actual
old and new incident half-words. -/
noncomputable def shrinkExtraRecords : (X.shrinkStatePass B κ hκ ready).Records :=
  fun s v ↦ X.packingData.shrinkSiteRecords X.shrinkNumber X.packingWidth B s
    (X.packingData.shrinkTermLayout B X.shrinkNumber X.packingWidth s) v

end Compression.State

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkProcedureHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local record bounds for a scheduled shrinking procedure

A scheduled shrinking step has the same fixed six-party template at every
remaining lane count. Transporting the lane length to the format of the
dyadic state pass preserves its chosen records and their bounds. Thus the
one-step history factor can be fixed before selecting the coefficient ring
or any solution of the template equations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.BlockSchedule.Templates

variable {k : Type*} [Field k] {S : BlockSchedule k}
variable (B : S.Templates) {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable (i : Fin S.steps)

/-- At the scheduled lane length, use all actual slot and resident motif
records of the selected dyadic state pass. -/
noncomputable def recordsAt {g n : ℕ}
    (h : n = packingLaneBits (S.degreeExponent i.castSucc) g)
    (X : State (S.degreeExponent i.castSucc) n) : (B.shrinkPassAt f hf i h X).Records := by
  subst n
  let hshrink := ((B.solution_iff f).mp hf).1
  exact (X.shrinkStatePass B.shrink (f ∘ Sum.inl) hshrink (S.shrink i)).slotRecords
    (X.shrinkExtraRecords B.shrink (f ∘ Sum.inl) hshrink (S.shrink i))

end Compression.BlockSchedule.Templates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_IteratedCompression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated compression with a fixed system of wire identities

Theorem 7.1 of *VP and VNP differ over every field*. The expansion here uses
the packed six-party substeps and the port refresh on the actual lifted
slots. Its finite templates, degree schedule, number of lane coordinates
per block, energy allowance, and per-vertex history bound are fixed before
choosing a network or the number of blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

namespace BlockSchedule.Templates

open MotifConversion

variable {k : Type*} [Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)

/-- The paper's `C₂`, enlarged to at least two. -/
noncomputable def growthConstant : ℕ := max 2 (B.recordLimit ^ (S.steps + 1))

end BlockSchedule.Templates

open SpectralGeometry

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleLists
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_coe _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.motifLaneEquiv_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.sourceLane_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_add _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_zero _root_.OAI.Computability.VPVNP.Compression.sourcePosition_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.Compression.translateArc_add _root_.OAI.Computability.VPVNP.Compression.translateArc_zero _root_.OAI.Computability.VPVNP.Compression.translateSite_add _root_.OAI.Computability.VPVNP.Compression.translateSite_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning original wires into the two lists of each packed bundle

In the first scan of Appendix E, an arc thick at both ends belongs to the
payload of its source bundle. Every other arc is a CD motif assigned to the
bundle of its thin C endpoint. The classified arc directory supplies one row
identifier per original arc. The native bounded-append pass then visits each
original arc once, recording its identifier in exactly one row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleLists

open Compression Compression.PackingData BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

variable {V H Tag L : Type} {d c A n : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- The left row over a port consists of exactly its original thick wires. -/
def thickEquiv (b : Port V Tag L d) : {a // bucketOf P a = .inl b} ≃ P.ThickFiber b where
  toFun x := by
    have h : P.thick (sourcePosition x.val) ∧ P.thick (sourcePosition (P.actual x.val)) := by
      by_contra hn
      simpa [bucketOf, hn] using x.prop
    exact ⟨⟨x.val,h⟩, by simpa [bucketOf,h] using x.prop⟩
  invFun x := ⟨x.val.val, (bucketOf_thick P x.val).trans (congrArg Sum.inl x.prop)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- The right row over a port consists of exactly its assigned CD motifs. -/
def motifEquiv (b : Port V Tag L d) : {a // bucketOf P a = .inr b} ≃ P.MotifFiber b where
  toFun x := by
    have h : ¬ (P.thick (sourcePosition x.val) ∧ P.thick (sourcePosition (P.actual x.val))) := by
      intro ht
      simpa [bucketOf, ht] using x.prop
    exact ⟨⟨x.val,h⟩, by simpa [bucketOf,h] using x.prop⟩
  invFun x := ⟨x.val.val, (bucketOf_motif P x.val).trans (congrArg Sum.inr x.prop)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Number the thick-wire rows first and the CD motif rows second, using the same site-and-slot
order in each half. -/
def bucketIndex (site : Site V Tag L ≃ Fin n) : Bucket V Tag L d ≃ Fin (n*d+n*d) :=
  ((portIndex site).sumCongr (portIndex site)).trans finSumFinEquiv

variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

/-- Map a physical old arc identifier to the encoded row that collects it during bounded
append. -/
def wordOwner : Word w → Word w := encodedPlacement arcs (bucketIndex site) (bucketOf P)

/-- The number of thick wires or motif pieces expected in a classified bundle row. -/
def rowLength : Bucket V Tag L d → ℕ :=
  Sum.elim (fun _ ↦ 2^c*d/4) (fun _ ↦ pieceCount d c)

end CompressorRecords.BundleLists

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary paths through a local compression history

Section 13 reads the old half-indices of each child once, then uses the same
arguments in the local map tests and the child's expansion. An absorbed
supply field is owned by one site and has just one code even if several map
arguments read it. These readers operate on a shared suffix of a binary
stream, so the encoding of a site can be followed immediately by its siblings.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open CompressorRecords NetworkKernel
open scoped Classical

/-- Outgoing and incoming indices are independent, also for a self-loop. -/
def half (N : Network) (v : N.Site) (src : Order {e // v = N.src e})
    (dst : Order {e // v = N.dst e}) (payload : ∀ e, ChoiceReader (N.Payload e)) :
    ChoiceReader (N.Half v) :=
  pair (fiber N.src v src payload) (fiber N.dst v dst payload)

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}

/-- Read the old half-bits, the local kernel choices, and then each child.
Kernel checks see the same arguments passed to the child readers. -/
def pushReader {N : Network} (t : Term A N) (o : LocalOrder t)
    (payload : ∀ e, ChoiceReader (N.Payload e))
    (F : Factors A N) (W : ∀ u b, MonomialWitness κ (F u b))
    (child : ∀ u b, ChoiceReader (W u b).Choice)
    (K : ∀ v a z, MonomialWitness κ (t.kernel v a z))
    (kernel : ∀ v a z, ChoiceReader (K v a z).Choice)
    (v : t.output.Site) (z : t.output.Half v) :
    ChoiceReader (t.pushWitness F W K v z).Choice :=
  ((fiber t.place v (o.children v) (fun u => half N u (o.outgoing u) (o.incoming u) payload)).sigma
    (fun a => (pair (kernel v a z)
      ((o.children v).reader fun u => child u.val (a u.val u.prop))).reindex (Equiv.prodComm _ _))).reindex
    (t.pushChoice F W K v z).symm

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationHistoryBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size of the binary stream at a final vertex

Only locally summed fields contribute bits at an internal history node.
The other bits belong to the placement-fiber children. This gives the
same recursion as the occurrence count in Theorem 7.1, with the maximum
per-record or initial-validator bit length as its multiplier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel CompressorRecords Compression
open scoped Classical

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A} {N Y : Network}

/-- Local vertex factors with their finite monomial choices and binary
readers. The factor may depend on independently chosen half-wires. -/
structure SiteParsers (κ : Label → A) (N : Network) where
  /-- Value of each site's factor as a function of its incident half-wire assignment. -/
  factors : Factors A N
  /-- Finite monomial expansion of each site factor at the given half-wire assignment. -/
  witnesses : ∀ u b, MonomialWitness κ (factors u b)
  /-- Binary reader for a monomial witness choice at a site with the specified incident
  half-wire assignment. -/
  read : ∀ u b, ChoiceReader (witnesses u b).Choice

/-- Push the input site factors and their parsers through the term. The output parser reads the
old halves, a local kernel choice, and the children in descriptor order. -/
noncomputable def TermParsers.push {t : Term A N} (r : TermParsers κ t) (P : SiteParsers κ N) :
    SiteParsers κ t.output where
  factors := t.push P.factors
  witnesses := t.pushWitness P.factors P.witnesses r.witness
  read := pushReader t r.order r.payload P.factors P.witnesses P.read r.witness r.read

/-- Parsers for the actual terms on one selected branch. -/
def ChainParsers (κ : Label → A) {N Y : Network} : TermChain A N Y → Type 1
  | .done _ => PUnit
  | .more t _ tail => TermParsers κ t × ChainParsers κ tail

/-- Propagate the initial site parsers through each term to obtain parsers for the final
network. -/
noncomputable def finalParsers {N Y : Network} (c : TermChain A N Y) (r : ChainParsers κ c) (P : SiteParsers κ N) :
    SiteParsers κ Y :=
  match c with
  | .done _ => P
  | .more _ _ tail => finalParsers tail r.2 (r.1.push P)

end PairSimulation.LocalHistory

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

/-- Each scalar can be recovered by its ordinary header load without truncation. -/
def Present (p : Pass a b) (vertices laneBits : ℕ) (src : Word w) (m : Memory w) : Prop :=
  ∀ j : Fin 6, (headerCell m src j.val).val = values p vertices laneBits j

end CompressorRecords.DescriptorSpace.Scalars

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlowFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Event support of the private compressor computations

An accepting flow with an empty choice tape fixes its entire event list.
A flow containing only register operations and control transfers accesses
no external cells, including when its finite execution takes loop branches.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlowFootprint

open BurstRAM PrimedInputRAM PrimedStackRAM SourceTransport

variable {w r k : ℕ}

theorem events_eq {f : Flow r k} {pub : Fin k → Word w} {s : Word w} {rs r₁ r₂ : Regs w r}
    {m m₁ m₂ : Memory w} {es fs : List (Event w)}
    (first : Flow.Exec pub s f rs m es r₁ m₁) (empty : choiceBits es = [])
    (second : Flow.Exec pub s f rs m fs r₂ m₂) : es = fs := by
  let left : Report w := ⟨es,none⟩
  let right : Report w := ⟨fs,none⟩
  have a := (Flow.template_execute_iff f none pub s (fun _ => 0) rs m (es.length+1) [] left).mpr
    ⟨r₁,m₁,first,rfl,Nat.lt_succ_self _,empty⟩
  have b := (Flow.template_execute_iff f none pub s (fun _ => 0) rs m (fs.length+1) ([] ++ choiceBits fs) right).mpr
    ⟨r₂,m₂,second,rfl,Nat.lt_succ_self _,rfl⟩
  exact congrArg Report.events (execute_prefix_unique a b).2

/-- Recursively check that every instruction in a flow avoids external memory reads and writes. -/
def privateOnly : Flow r k → Bool
  | .line op => privateOp op
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .branch a b => privateOnly a && privateOnly b
  | .whileLt _ _ a => privateOnly a

theorem private_tick {op : Op r k} {pub : Fin k → Word w} {s : Word w}
    {rs out : Regs w r} {m post : Memory w} {e : Event w}
    (code : privateOp op = true) (run : op.effect pub s rs m = some (e,out,post)) : e = .tick := by
  cases op <;> simp only [privateOp,Bool.false_eq_true] at code
  all_goals simp only [Op.effect,Option.some.injEq,Prod.mk.injEq] at run
  all_goals first | exact run.1.symm | split at run <;> simp_all

theorem noProbes {f : Flow r k} {pub : Fin k → Word w} {s rs m es out post}
    (code : privateOnly f = true) (run : Flow.Exec pub s f rs m es out post) :
    countProbes es = 0 := by
  have add (es fs : List (Event w)) : countProbes (es ++ fs) = countProbes es + countProbes fs := by
    induction es with
    | nil => simp [countProbes]
    | cons e es ih => cases e <;> simp [countProbes,ih,Nat.add_assoc]
  induction run with
  | line h => rw [private_tick code h]; rfl
  | seq _ _ ih ih' =>
    have both := Bool.and_eq_true_iff.mp code
    rw [add,ih both.1,ih' both.2]
  | ifEqYes _ _ ih | ifLtYes _ _ ih | branchYes _ ih => exact ih (Bool.and_eq_true_iff.mp code).1
  | ifEqNo _ _ ih | ifLtNo _ _ ih | branchNo _ ih => exact ih (Bool.and_eq_true_iff.mp code).2
  | whileDone => rfl
  | whileStep _ _ _ ih ih' => simp only [countProbes,add,ih code,ih' code,Nat.add_zero]

end CompressorRecords.FlowFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- At either end, normalizing all motif lanes gives a bijection of the actual
incidence fiber with the fiber used in the sorted base graph. -/
def incidentBaseEquiv (layout : Bool) (pick : Fin 4 → PackedRole) (s : Site V Tag L) :
    {i : Id P.Motif subdiv // endpoint (P.survivingRole layout) pick i = s} ≃
      {z : Id P.BaseMotif subdiv // endpoint (P.roleBase layout) pick z = packedBase s} :=
  (endpointFiberEquiv (P.survivingRole layout) pick subdiv s).trans
    ((Equiv.sigmaCongrRight fun t ↦
      (P.baseRoleFiberEquiv (P.survivingRole layout (pick t))
        (P.survivingRole_translate layout (pick t)) (packedBase s) s.2.2).symm.prodCongr
          (Equiv.refl (Fin (subdiv t)))).trans
      (endpointFiberEquiv (P.roleBase layout) pick subdiv (packedBase s)).symm)

@[simp] theorem incidentBaseEquiv_val (layout : Bool) (pick : Fin 4 → PackedRole)
    (s : Site V Tag L) (a) :
    (incidentBaseEquiv P subdiv layout pick s a).val = baseId P subdiv a.val := rfl

variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J)

/-- Integer key stored in the incoming or outgoing incidence row. -/
def relativeKey (i : Id P.Motif subdiv) : Fin (keyCount N J d c subdiv) :=
  P.slotIdentifier vertices tags subdiv (baseId P subdiv i)

/-- A record ID keeps the original absolute lane of the motif. Dummies are
indexed by their absolute source site and local dummy number. -/
def arcAddress (lanes : L ≃ Fin nL) (deficit : ℕ) :
    (Id P.Motif subdiv ⊕ Site V Tag L × Fin deficit) ↪
      Fin (keyCount N J d c subdiv * nL + (N * (J * nL)) * deficit) := by
  let genuine : Id P.Motif subdiv ↪ Fin (keyCount N J d c subdiv * nL) := {
    toFun := fun i ↦ finProdFinEquiv (relativeKey P subdiv vertices tags i, lanes (P.sourceLane i.2.1))
    inj' := by
      rintro ⟨t, m, h⟩ ⟨t', m', h'⟩ e
      obtain ⟨eb, eg⟩ := Prod.mk.inj (finProdFinEquiv.injective e)
      have ez := P.slotIdentifier_injective vertices tags subdiv eb
      change (⟨t, P.baseMotif m, h⟩ : Id P.BaseMotif subdiv) = ⟨t', P.baseMotif m', h'⟩ at ez
      obtain rfl : t = t' := congrArg Sigma.fst ez
      have emh : (P.baseMotif m, h) = (P.baseMotif m', h') := eq_of_heq (Sigma.mk.inj_iff.mp ez).2
      obtain rfl : m = m' := P.motifLaneEquiv.injective (Prod.ext (Prod.mk.inj emh).1 (lanes.injective eg))
      obtain rfl := Prod.mk.inj emh |>.2
      rfl }
  let site := (vertices.prodCongr ((tags.prodCongr lanes).trans finProdFinEquiv)).trans finProdFinEquiv
  let dummy := (site.prodCongr (Equiv.refl (Fin deficit))).trans finProdFinEquiv
  exact (genuine.sumMap dummy.toEmbedding).trans finSumFinEquiv.toEmbedding

open BurstRAM.PrivateRAM PrimedStackRAM

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotAddresses
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning the address space for surviving slot records

The absolute arc record uses a mixed-radix word. Every address can be decoded
locally into an old arc, a role edge, a subdivision, and an absolute lane,
or into a dummy site and dummy number. Only thick–thick old arcs and subdivision
numbers outside their type's range leave holes in this space.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Slots

open Compression Compression.PackingData Compression.SurvivingSlots

variable {V H Tag L : Type*} {d c N J nL : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL) (pad : ℕ)

/-- Identifier of a surviving arc, either a role edge and subdivision of a motif or a dummy
slot at a packed site. -/
abbrev ActualId := Id P.Motif subdiv ⊕ Site V Tag L × Fin pad

abbrev Candidate (V H Tag L : Type*) (d c pad m : ℕ) :=
  ((Fin 4 × ((V × Tag × Fin d × BitWord c × H) × Fin m)) × L) ⊕ Site V Tag L × Fin pad

def candidateIndex : Candidate V H Tag L d c pad (∑ t, subdiv t) ≃
    Fin (RecordCount N J nL d c pad subdiv) :=
  let old := pairCode vertices (pairCode tags (pairCode (Equiv.refl (Fin d))
    (pairCode (bitWordFinEquiv c) P.slotLabel)))
  let key := pairCode (Equiv.refl (Fin 4)) (pairCode old (Equiv.refl (Fin (∑ t, subdiv t))))
  let site := pairCode vertices (pairCode tags lanes)
  ((pairCode key lanes).sumCongr (pairCode site (Equiv.refl (Fin pad)))).trans finSumFinEquiv

def toCandidate : ActualId P subdiv pad → Candidate V H Tag L d c pad (∑ t, subdiv t)
  | .inr x => .inr x
  | .inl ⟨t, m, j⟩ =>
    let a := m.val
    let h : subdiv t ≤ ∑ t, subdiv t :=
      Finset.single_le_sum (fun t _ ↦ Nat.zero_le (subdiv t)) (Finset.mem_univ _)
    .inl ((t, ((a.1.1.1, a.1.1.2.1, a.1.2, a.2), j.castLE h)), P.sourceLane m)

def fromCandidate : Candidate V H Tag L d c pad (∑ t, subdiv t) → Option (ActualId P subdiv pad)
  | .inr x => some (.inr x)
  | .inl ((t, ((v, tag, slot, bits, h), j)), g) =>
    let a : Arc V H Tag L d c := (((v,tag,g),slot),bits,h)
    if hj : j.val < subdiv t then
      if hm : ¬ (P.thick (sourcePosition a) ∧ P.thick (sourcePosition (P.actual a))) then
        some (.inl ⟨t, ⟨a, hm⟩, ⟨j.val, hj⟩⟩)
      else none
    else none

theorem from_to (e : ActualId P subdiv pad) :
    fromCandidate P subdiv pad (toCandidate P subdiv pad e) = some e := by
  rcases e with ⟨t,⟨⟨⟨⟨v, tag, g⟩, slot⟩, bits,h⟩, hm⟩, j⟩ | x
  · have hg : P.sourceLane ⟨(((v,tag,g),slot),bits,h), hm⟩ = g := rfl
    simp only [toCandidate, fromCandidate, hg, Fin.val_castLE, dite_eq_left j.isLt, dite_eq_left hm]
  · rfl

theorem to_from {x : Candidate V H Tag L d c pad (∑ t, subdiv t)} {e : ActualId P subdiv pad}
    (h : fromCandidate P subdiv pad x = some e) : toCandidate P subdiv pad e = x := by
  rcases x with ⟨⟨t,⟨⟨v, tag, slot, bits,h'⟩, j⟩⟩, g⟩ | x
  · by_cases hj : j.val < subdiv t
    · let a : Arc V H Tag L d c := (((v, tag, g), slot), bits, h')
      by_cases hm : ¬ (P.thick (sourcePosition a) ∧ P.thick (sourcePosition (P.actual a)))
      · dsimp only [a] at hm
        simp only [fromCandidate, dite_eq_left hj, dite_eq_left hm, Option.some.injEq] at h
        rw [← h]; rfl
      · dsimp only [a] at hm
        simp only [fromCandidate, dite_eq_left hj, dite_eq_right hm, reduceCtorEq] at h
    · simp only [fromCandidate, dite_eq_right hj, reduceCtorEq] at h
  · cases h; rfl

/-- Random-access decode of one numeric arc address. -/
def decodeArc (a : Fin (RecordCount N J nL d c pad subdiv)) : Option (ActualId P subdiv pad) :=
  fromCandidate P subdiv pad ((candidateIndex P subdiv vertices tags lanes pad).symm a)

theorem candidateIndex_actual (e : ActualId P subdiv pad) :
    candidateIndex P subdiv vertices tags lanes pad (toCandidate P subdiv pad e) =
      arcAddress P subdiv vertices tags lanes pad e := by
  rcases e with ⟨t, m, j⟩ | x <;> rfl

/-- Scanning numeric addresses visits every genuine or dummy arc exactly once. -/
theorem decodeArc_eq_some (a : Fin (RecordCount N J nL d c pad subdiv)) (e : ActualId P subdiv pad) :
    decodeArc P subdiv vertices tags lanes pad a = some e ↔ arcAddress P subdiv vertices tags lanes pad e = a := by
  let f := candidateIndex P subdiv vertices tags lanes pad
  rw [← candidateIndex_actual]
  change fromCandidate P subdiv pad (f.symm a) = some e ↔ f (toCandidate P subdiv pad e) = a
  constructor
  · intro h; rw [to_from P subdiv pad h, f.apply_symm_apply]
  · intro h; rw [← h, f.symm_apply_apply, from_to]

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The orientation bit selects the outgoing (false) or incoming (true) role. -/
def endRole (layout side : Bool) : Fin 4 → PackedRole :=
  if side then targetRole layout else sourceRole layout

/-- From the source site of a dummy, recover its site at the selected end. -/
def dummyEnd (side : Bool) : Equiv.Perm (Site V Tag L) :=
  if side then
    (Equiv.prodAssoc V Tag L).symm.trans
      (((cycleTags tags).prodCongr (Equiv.refl L)).trans (Equiv.prodAssoc V Tag L))
  else Equiv.refl _

/-- The actual endpoint used as the owner of an arc record's field. -/
def actualEnd (layout side : Bool) : ActualId P subdiv pad → Site V Tag L :=
  Sum.elim (endpoint (P.survivingRole layout) (endRole layout side))
    (fun x ↦ dummyEnd tags side x.1)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

theorem genuineEnd_card (hc : 2 ≤ c) (layout side : Bool) (s : Site V Tag L) :
    Fintype.card {i : Id P.Motif subdiv // endpoint (P.survivingRole layout) (endRole layout side) i = s} =
      survivingDegree d c subdiv := by
  cases side
  · exact (P.survivingSlot_degree hc layout subdiv s).1
  · exact (P.survivingSlot_degree hc layout subdiv s).2

def dummyFiberEquiv (side : Bool) (s : Site V Tag L) :
    {x : Site V Tag L × Fin pad // dummyEnd tags side x.1 = s} ≃ Fin pad where
  toFun x := x.1.2
  invFun j := ⟨((dummyEnd tags side).symm s, j), (dummyEnd tags side).apply_symm_apply _⟩
  left_inv x := Subtype.ext (Prod.ext ((dummyEnd tags side).symm_apply_eq.mpr x.2.symm) rfl)
  right_inv _ := rfl

/-- Every actual endpoint has all the surviving slots and every padding slot. -/
theorem actualEnd_card (hc : 2 ≤ c) (layout side : Bool) (s : Site V Tag L) :
    Fintype.card {i : ActualId P subdiv pad // actualEnd P subdiv tags layout side i = s} =
      survivingDegree d c subdiv + pad := by
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  exact congrArg₂ (· + ·) (genuineEnd_card P subdiv hc layout side s)
    ((Fintype.card_congr (dummyFiberEquiv tags side (pad := pad) s)).trans (Fintype.card_fin pad))

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filling the local slot arrays in address order

A scan over absolute endpoint fields visits each genuine arc in relative-key
order, followed by the padding arcs. Nonexistent mixed-radix IDs are each
sent to a separate unused row, so the scan requires no preliminary compacting
pass. Each real row then contains the absolute field addresses in slot order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotSchedule

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {E : Type*} {A B w : ℕ} (D : Directory E A B)

/-- Direct row lookup and its inverse, after both native array passes. -/
structure Tables [Fintype E] (deg rows inverse : ℕ) (hc : ∀ b, Fintype.card {e // D.owner e = b} = deg)
    (m : Memory w) : Prop where
  bySlot : ∀ e, m (rows + (sortedFields D deg hc e).val) = Fin.ofNat _ (D.address e).val
  byField : ∀ e, m (inverse + (D.address e).val) = Fin.ofNat _ (sortedFields D deg hc e).val

end CompressorRecords.SlotSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotNetwork
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected shrinking layout in the RAM slot directory

Both ends of an actual arc have adjacent field identifiers. The low bit is
zero for the outgoing end and one for the incoming end. The real owner array
uses the same convention on absolute sites. The native row and inverse scans
therefore leave two direct tables from which the next substep can query its
incoming site and slot using its outgoing site and slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotSchedule

open Compression Compression.PackingData Compression.SurvivingSlots Slots BurstRAM

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- Direct mixed-radix index of one absolute site. -/
def siteIndex : Site V Tag L ≃ Fin (N*(J*nL)) :=
  (vertices.prodCongr ((tags.prodCongr lanes).trans finProdFinEquiv)).trans finProdFinEquiv

/-- Decode one candidate field by splitting off its side bit and using the
actual arc-address decoder. The owners are the two role endpoints of the
chosen layout, including the cyclic target of each padding arc. -/
def slotDirectory (layout : Bool) : Directory (ActualId P subdiv pad × Fin 2)
    (RecordCount N J nL d c pad subdiv * 2) ((N*(J*nL))*2) where
  address := endpointAddress (arcAddress P subdiv vertices tags lanes pad)
  decode := fun j ↦ let p := finProdFinEquiv.symm j
    (decodeArc P subdiv vertices tags lanes pad p.1).map fun i ↦ (i,p.2)
  decode_eq_some := by
    intro j ⟨i,s⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
    simp only [Equiv.symm_apply_apply]
    change _ ↔ finProdFinEquiv (arcAddress P subdiv vertices tags lanes pad i,s) = finProdFinEquiv (a,b)
    simp only [Option.map_eq_some_iff, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨x,h,rfl,rfl⟩; exact ⟨(decodeArc_eq_some _ _ _ _ _ _ _ _).mp h, rfl⟩
    · rintro ⟨h,rfl⟩; exact ⟨i, (decodeArc_eq_some _ _ _ _ _ _ _ _).mpr h, rfl, rfl⟩
  owner := fun ⟨i,s⟩ ↦ finProdFinEquiv (siteIndex vertices tags lanes
    (actualEnd P subdiv tags layout (decide (s=1)) i),s)

theorem owner_iff (layout : Bool) (e : ActualId P subdiv pad × Fin 2) (s : Site V Tag L) (b : Fin 2) :
    (slotDirectory P subdiv vertices tags lanes layout).owner e = finProdFinEquiv (siteIndex vertices tags lanes s,b) ↔
      actualEnd P subdiv tags layout (decide (e.2=1)) e.1 = s ∧ e.2 = b := by
  simp only [slotDirectory, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- The two side arrays have exactly the common degree at each real owner. -/
theorem slotDirectory_degree (hc : 2 ≤ c) (layout : Bool) (b : Fin ((N*(J*nL))*2)) :
    Fintype.card {e // (slotDirectory P subdiv vertices tags lanes layout (pad := pad)).owner e = b} =
      survivingDegree d c subdiv + pad := by
  obtain ⟨⟨v,side⟩,rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨s,rfl⟩ := (siteIndex vertices tags lanes).surjective v
  let D := slotDirectory P subdiv vertices tags lanes layout (pad := pad)
  let t := finProdFinEquiv (siteIndex vertices tags lanes s,side)
  let eqv : {e // D.owner e = t} ≃ {i // actualEnd P subdiv tags layout (decide (side=1)) i = s} := {
    toFun e := ⟨e.val.1, by
      obtain ⟨h, hs⟩ := (owner_iff P subdiv vertices tags lanes layout e.val s side).mp e.prop
      simpa only [hs] using h⟩
    invFun i := ⟨(i.val,side), (owner_iff P subdiv vertices tags lanes layout _ _ _).mpr ⟨i.prop,rfl⟩⟩
    left_inv e := Subtype.ext (Prod.ext rfl ((owner_iff P subdiv vertices tags lanes layout e.val s side).mp e.prop).2.symm)
    right_inv _ := rfl }
  exact (Fintype.card_congr eqv).trans (actualEnd_card P subdiv tags hc layout (decide (side=1)) s)

open BurstRAM.PrivateRAM PrimedStackRAM

end CompressorRecords.SlotSchedule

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

/-- Dense old arc index with the original absolute lane as the least significant digit. -/
def oldArcIndex : Arc V H Tag L d c ≃ Fin (oldBaseArcCount N J d c * nL) :=
  let reorder : Arc V H Tag L d c ≃ (V × Tag × Fin d × BitWord c × H) × L :=
    ⟨fun a ↦ ((a.1.1.1, a.1.1.2.1, a.1.2, a.2), a.1.1.2.2),
     fun ⟨⟨v, t, k, w, h⟩, g⟩ ↦ (((v,t,g),k),w,h), fun _ ↦ rfl, fun _ ↦ rfl⟩
  reorder.trans (digitPair (digitPair vertices (digitPair tags (digitPair (Equiv.refl (Fin d))
    (digitPair (bitWordFinEquiv c) P.slotLabel)))) lanes)

open SlotSchedule

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Size of the absolute old-arc directory, counting all base arc identifiers across the
residual lanes. -/
abbrev absoluteCount := Slots.oldBaseArcCount (Fintype.card X.Base) (2^(Shrink.J a)) (2^a) (Shrink.colors a) * 2^g

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedScore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layout scores from the selected term records

For each motif the row stores its common repetition count and the payload
width of each of its eight supply coordinates. Adding selector bits recovers
the widths entering the two competing layout energies. Reindexing the sum by
the physical motif scan order proves that a strict comparison of the two
integer totals selects exactly the compressor's common layout.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedScore

open Compression ShrinkMotif ShrinkEnergy MotifConversion BurstRAM PairSimulation.LocalHistory
open scoped Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- An admissible shrinking choice for every motif of the current packing. -/
abbrev Selection := ∀ m, X.packingData.ShrinkChoice X.shrinkNumber X.packingWidth B.shrink m

end CompressorRecords.SelectedScore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Consecutive score, placement and role arrays for a selected shrinking term

The two scores and the chosen layout follow the actual motif term rows.
Four old-position columns then contain the selected placement, and four
words per absolute old arc contain its demand-role record.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedArena

open Compression BurstRAM
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- Number of old packed positions in this shrinking state, one for each base vertex and
packing-lane address. -/
abbrev positions := ShrinkRAM.PositionCount (Fintype.card X.Base) a g

end CompressorRecords.SelectedArena

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshNewSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

section Graph

variable {V H L : Type} {n r D dH d₀ : ℕ}
variable (vertices : V ≃ Fin n) (lanes : L ≃ Fin r)

/-- Embed a numerical array index into a word. -/
abbrev word (a : ℕ) : W bits := Fin.ofNat _ a

open MotifGrid MotifBlocks MotifConversion SpectralGeometry

end Graph


end CompressorRecords.PortRefresh.NewSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheduling the compressor's interval records

The source-major Cartesian scan uses one persistent pair number. Its quotient
and remainder select source and target fields in their two external arrays.
The output frame for that pair consists of three words, two offsets and a
length. Empty intersections have length zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceSchedule

open BurstRAM BurstRAM.PrivateRAM Compression.PackingData

variable {w : ℕ}

open SliceRAM.IndexedPair

open SliceRAM

/-- Endpoint-directory worker public data. -/
def adjacencyData (B : Word w) (m n : ℕ) : Fin 7 → Word w :=
  fun i => Fin.ofNat _ (adjNumbers B.val m n i)

variable {o t B : Word w} {m n : ℕ}

/-- The final table stores the three words for each nonempty pair and its
identifier in both compact incidence lists. Each list occupies the live prefix
of its bounded row, in the order of the candidate scan. -/
structure Stored (B : Word w) (old new : List ℕ) (initial mem : Memory w) : Prop where
  oldStarts : ∀ i, i < old.length →
    (mem (B.val+2+old.length+new.length+i)).val = (old.take i).sum
  newStarts : ∀ j, j < new.length →
    (mem (B.val+2+2*old.length+new.length+j)).val = (new.take j).sum
  lengths : ∀ k, k < old.length*new.length →
    (mem (frameHead B.val old.length new.length + 3*k + 2)).val = (sliceAt old new k).length
  offsets : ∀ k, k < old.length*new.length → 0 < (sliceAt old new k).length →
    (mem (frameHead B.val old.length new.length + 3*k)).val = (sliceAt old new k).sourceOffset ∧
    (mem (frameHead B.val old.length new.length + 3*k+1)).val = (sliceAt old new k).targetOffset
  oldRows : (oldBank (adjacencyData B old.length new.length)).Represents mem
    (fun k => (sliceAt old new k).length) (· / new.length) (old.length*new.length)
  newRows : (newBank (adjacencyData B old.length new.length)).Represents mem
    (fun k => (sliceAt old new k).length) (· % new.length) (old.length*new.length)
  outside : ∀ x, x < B.val ∨ stop B.val old.length new.length ≤ x → mem x = initial x

end CompressorRecords.SliceSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationAssemblyBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Per-vertex bit bounds on the actual repeated compressor

The field records of Theorem 7.1 cover each choice read below a selected
vertex. Joining two procedures and repeating a block preserve this
coverage at every selected term. This bounds the private binary string
at each final site, including independent old half-arc guesses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression NetworkKernel CompressorRecords
open scoped Classical

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

/-- Use the same order, arc payloads and kernel choices as the complete
history reader. -/
noncomputable def PassReaders.termParsers {a g b n : ℕ} {X : State a g} {p : StatePass R X b n}
    {W : p.MapWitnesses κ} (r : PassReaders p W) (i : p.step.Choice) : TermParsers κ (p.step.term i) :=
  ⟨r.order i, statePayload X, W i, r.kernel i⟩

def castParsers {N Y Z : Network} (e : N = Y) (c : TermChain R N Z) (r : ChainParsers κ c) :
    ChainParsers κ (e ▸ c) := by cases e; exact r

/-- Follow the actual term choices into the local subtree parsers of this
branch of the existing compression history. -/
noncomputable def branchParsers {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (W : E.MapWitnesses κ) (r : ExecutionReaders E W) (rec : E.Records) (z : E.Choices) :
    ChainParsers κ (E.termChain rec z) := by
  induction E with
  | done => exact PUnit.unit
  | more p tail ih =>
    exact ⟨r.1.termParsers z.1, castParsers (p.output_eq z.1).symm _ (ih z.1 (W.2 z.1) (r.2 z.1) (rec.2 z.1) z.2)⟩

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixRecordBounds)

open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates (recordsAt)

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalNativeRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The numerical site identifier stored in a word. -/
def siteWord (w : ℕ) (o : Order I) (x : I) : Word w := Fin.ofNat (2 ^ w) (o.entries.symm x).val

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Number of old positions scanned for children, counting every packing lane at every base
vertex. -/
abbrev oldCount := Fintype.card X.Base * 2^(packingLaneBits a g)
/-- Number of packed sites receiving child rows, one for each base vertex, tag, and residual
lane. -/
abbrev newCount := Fintype.card X.Base * (2^(Shrink.J a) * 2^g)

open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

end CompressorRecords.ShrinkPreimages

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationPrivateFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Private bit fields in a final-site call

A guess writes each consumed branch bit to one private word. A copy uses the
same storage order and takes each bit from an existing private slice. The two
fragments accept arbitrary program labels and leave the external memory and
the registers of the enclosing traversal available to their continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.PrivateFields

open BurstRAM BurstRAM.PrivateRAM PrimedCounter.GuessWord
open scoped Fin.CommRing

variable {w p r k : ℕ}

abbrev word (w n : ℕ) : Word w := (n : Word w)

/-- Each private cell holds the word zero or one. -/
def bitValue (w : ℕ) (b : Bool) : Word w := if b then 1 else 0

end PairSimulation.PrivateFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeArguments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The private argument buffer for a descriptor node

One contiguous interval per node holds its outgoing half-wire bits followed
by its incoming half-wire bits. An incoming slot looks up the width of the
matched outgoing arc. The two half-wires are independent in a child guess,
including when the graph has parallel arcs or loops. A child later reads
exactly the private words that its parent filled.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments

open BurstRAM BurstRAM.PrivateRAM Compression LocalHistory CompressorRecords
open scoped Fin.CommRing

variable {a g : ℕ} (X : State a g) (u : X.network.Site)

/-- The actual slot field as seen by the old vertex, independently at each end. -/
noncomputable def fieldBits (h : X.network.Half u) (dir : Bool) (j : Fin (2 ^ a)) :
    Fin (X.halfWidth u dir j) → Bool :=
  match dir with
  | false => let e := (outgoingOrder X u).entries j; h.1 e.val e.property
  | true => let e := (incomingOrder X u).entries j; h.2 e.val e.property

/-- The half-wire bit strings at site `u` in numbered slot order, using outgoing arcs for
`false` and incoming arcs for `true`. -/
noncomputable def fields (h : X.network.Half u) (dir : Bool) : List (List Bool) :=
  List.ofFn fun j ↦ List.ofFn (fieldBits X u h dir j)

/-- Concatenation used both when a parent guesses a child and at its later visit. -/
noncomputable def packed (h : X.network.Half u) : List Bool :=
  (fields X u h false).flatten ++ (fields X u h true).flatten

end PairSimulation.NodeArguments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalRoles
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing local vertex visits by their actual compressor pass

A cursor input is visited as a leaf. Each later descriptor belongs to the
output of a particular selected shrinking or refresh pass. Its tag comes from
that pass's origin before the state and its term are erased to a history.
The resulting tagged layers retain the same order and placement fibers as the
selected local parsers used by the native depth-first traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRoles

open CompressorRecords Compression LocalHistory TraversalRows BurstRAM
open scoped Fin.CommRing

/-- Row identifiers and the visit operation for one layer. -/
structure TaggedLayer where
  /-- The selected DFS layer of site rows and their child ordinals. -/
  layer : Layer
  /-- Producing role used to dispatch visits to the rows of this tagged layer. -/
  role : Role

/-- Header bases in the tag table use the exact prefix of selected output sizes. -/
def layerBase (cap base : ℕ) (ls : List TaggedLayer) (i : ℕ) : ℕ :=
  base + words cap ((ls.take i).map TaggedLayer.layer)

variable {k R : Type*} [Field k] [CommRing R] {S : BlockSchedule k}
variable {B : S.Templates} {f : B.Entry → R} {hf : B.IsSolution f}

/-- Pattern-match on the actual scheduled pass, including its input state and
proof that it is the corresponding shrinking or refresh operation. -/
def ofOrigin {a g b n : ℕ} {X : State a g} {p : StatePass R X b n} :
    PassOrigin B f hf p → Role
  | .shrink _ _ _ => .shrink
  | .refresh _ => .refresh

variable (B f hf)

/-- Recover a selected output layer's role from the origin of its elementary compression pass. -/
def tagLevel (v : SelectedLevel B f hf) : Role := ofOrigin v.origin

end PairSimulation.TraversalRoles

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDemandScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable (ref : Memory w)

section Graph

variable {a g : ℕ} (X : State a (a+g)) (ties : Fin t ≃ Tie (2^a))
  (q : Fin 8 → W w) (out : W w)

/-- Base address handed to the term verifier for this block. -/
def rowBase (t : ℕ) (out : W w) (s : X.Base × BitWord g) : W w :=
  out + word ((blocks X s).val*t)

end Graph

end CompressorRecords.PortRefresh.DemandScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPrepare
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "V" => Fintype.card X.Base
local notation "N" => V * 2^a * 2^g
local notation "S" => N * 2^a

/-- The directory fields needed after the demand scan, including both physical endpoints
of every segment and the individual old width at each end. -/
structure SegmentFields (fit : S ≤ 2^bits) (m : Memory bits) : Prop where
  target : ∀ b, (cell q m 2 (bundleWord O fit b)).val = (O (bundleTarget (splitSlots X) b)).val
  total : ∀ b, (cell q m 4 (bundleWord O fit b)).val = ∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j
  segments : ∀ e : DyadicArc X.Base (BitWord g) a,
    let i := idWord O fit e
    let j := idWord O fit (oldPortMatching (splitSlots X) (bitWordFinEquiv a) e)
    let r := outgoingRecord (splitSlots X) (bitWordFinEquiv a) (splitWidths X) e
    (cell q m 1 i).val = r.width ∧ (cell q m 5 i).val = r.offset ∧
      (cell q m 6 j).val = r.offset ∧ (cell q m 7 j).val = r.width

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshSupplyScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable (p : Fin 7 → BurstRAM.Word bits)

section Dyadic

open SpectralGeometry MotifConversion

variable {a g a₀ dH : ℕ} {K : Type*} [_root_.Field K] {c₁ c₂ : ℝ}
  (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock K (expanderSupply E hdH conn) (2^a₀) c₁ c₂)
  (choice : DyadicRefreshChoice X E hdH conn F)
  (termBase : BurstRAM.Word bits) (stride : ℕ) (supplyBase : BurstRAM.Word bits)

local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X)

/-- Term records are indexed by base vertex and residual lane. -/
def recordBase (s : X.Base × BitWord g) : BurstRAM.Word bits :=
  termBase + word ((X.baseIndex s.1).val * 2^g + (bitWordFinEquiv g s.2).val) * word stride

/-- The two physical fields consumed from each selected term. The outer vector uses
the port/expander-slot order of the term writer. -/
structure TermFields (m : Memory bits) : Prop where
  fits : ∀ s, (recordBase X termBase stride s).val + 2 + 2^a * dH < 2^bits
  repetitions : ∀ s, m ((recordBase X termBase stride s).val+1) = word (MotifConversion.repetitions F (demand s))
  payload : ∀ s (e : Fin (2^a) × Fin dH),
    m ((recordBase X termBase stride s).val+2+e.1.val*dH+e.2.val) = word ((choice s).val e)

end Dyadic
end CompressorRecords.PortRefresh.SupplyScan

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

/-- Public scratch operand zero gives the port count, and operands one through seven give the
segment-column addresses. -/
def scratch (bits : ℕ) (c : Fin 8) : W bits :=
  if c = 0 then word P.ports else word (P.start+(c.val-1)*P.segments)

end Plan

end CompressorRecords.PortRefresh.Allocation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshArgumentAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiled addresses of a node's independent slot arguments

An argument buffer stores all outgoing fields followed by all incoming
fields. At an incoming port, the inverse incidence record identifies the
outgoing arc whose width must be counted. Static and runtime slot numbers
use the same ordering and the same width columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.ArgumentAddress

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe
open PairSimulation.NodeArguments

variable {a g w d : ℕ}

variable (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable (I : Input) (X : State a g) (u : X.network.Site) (T : IncidenceDirectory w)
  (A : Arena) (node : ℕ)

/-- Number a site by its base vertex and binary lane, with the lane as the low-order field. -/
def siteOrdinal : ℕ := (X.baseIndex u.1).val * 2^g + (bitWordFinEquiv g u.2).val

end CompressorRecords.PortRefresh.ArgumentAddress

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationDFSHooks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linking final-vertex work to the native traversal

A local vertex routine may consume private choices and update its scratch
arrays, including the histogram above the stack. The dispatcher pops its
descriptor address and gives it control. Its return resumes the stored child
scan. This composition accounts separately for the routine's actual trace
and the traversal's reads, with the same unused stream suffix throughout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.DFS

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w p r k : ℕ}

/-- The portion of private memory at word addresses greater than or equal to the exclusive
stack end. Local visit routines use these cells for arguments and accumulated histogram
entries. -/
abbrev Scratch (w endAddr : ℕ) := {a : Word w // endAddr ≤ a.val} → Word w

/-- Restrict a machine's private memory to addresses at or above the stack end, giving the
scratch state passed to a local visit. -/
def scratch (endAddr : ℕ) (priv : Word w → Word w) : Scratch w endAddr := fun a => priv a.val

end PairSimulation.DFS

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
open OperandInputs PairSimulation PairSimulation.NodeArguments DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

/-- Typed values in the persisted level headers used by the actual refresh expression
bank. The two canonical incidence arrays may occupy separate physical regions. -/
structure Geometry (V g oldHead newHead start : ℕ) (A : Arena) (T U : IncidenceDirectory w)
    (m : Memory w) : Prop where
  oldRoom : oldHead + 60 < 2 ^ w
  newRoom : newHead + 59 < 2 ^ w
  vertices : m (oldHead + 0) = word V
  residual : m (oldHead + 3) = word (2 ^ g)
  arena : m (oldHead + 17) = word A.start
  stride : m (oldHead + 18) = word A.stride
  oldIncidence : ∀ c : Fin 6, m (oldHead + 54 + c.val) = T.column c
  newIncidence : ∀ c : Fin 6, m (newHead + 54 + c.val) = U.column c
  scratch : m (oldHead + 60) = word start

variable (s : LevelRecipe.Shape)
  {g : ℕ}
  (X : State s.a (s.a + g))
  (p : (X.Base × BitWord g) × Fin (2 ^ s.a))
  (P : SlotGraph (Fin (2 ^ s.a)) s.dH)
  (hD : 1 < 2 ^ s.a)
  (hd : s.dH + 1 ≤ 2 ^ s.a₀)
  (internal : X.Base × BitWord g → Fin (2 ^ s.a) × Fin s.dH → ℕ)
  (A : Arena)
  (T U : IncidenceDirectory w)

/-- Both pointer banks as emitted by the native incidence/table-head publisher. -/
structure HeadBank (L : Layout) (i rows : ℕ) (m : Memory w) : Prop where
  incidence : ∀ c : Fin 6, m (incidenceHead L i c) = word (incidenceBase L i rows c)
  tables : ∀ c : Fin L.shape.tables, m (tableHead L i c) = word (tableBase L i c)

end CompressorRecords.PortRefresh.TraversalHeaders

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCurrentGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The current graph at a selected compression boundary

A boundary carries the actual terminal scalars and the packed incidence
columns of its current state. The initial position count is retained at
level zero. Publishing the next header preserves the current graph's old
incidence columns, even at the first shrinking substep.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CurrentGraph

open BurstRAM Compression DescriptorSpace BlockHeaderRun PortRefresh.TraversalHeaders SourceTransport
open scoped Fin.CommRing

variable {w a g : ℕ}

/-- The part of the initial physical header used at subsequent levels. -/
structure Startup (L : Layout) (n : ℕ) (m : Memory w) : Prop where
  counts : ∃ V D lanes, DescriptorHeads.CountsAt (header w L 0) m V D lanes ∧ V*lanes=L.positions
  arena : (m (levelStart L 0+14)).val=endAddress L
  levels : (m (levelStart L 0+28)).val=L.levels
  length : (m (levelStart L 0+29)).val=n

/-- The current level's terminal scalars, pointer bank and packed incidence represent its
state, with the startup data still present at level zero. -/
structure Current (L : Layout) (i : ℕ) (X : State a g) (n : ℕ) (m : Memory w) : Prop where
  terminal : Scalars.Present (.terminal a) (Fintype.card X.Base) g (header w L i) m
  heads : HeadBank L i (IncidenceDirectory.slotCount X) m
  incidence : (packedIncidence L w i (IncidenceDirectory.slotCount X)).Represents X m
  startup : Startup L n m

end CompressorRecords.CurrentGraph

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveHeaderUnique
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniqueness of the native header path

A successful call with the empty choice string executes no binary-choice
instruction. All surplus choices are therefore rejected. Repeating this
argument along the verified header stages proves exact path uniqueness,
including the position of the accepting call.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

/-- A successful empty-input call forces both its branch input and its report. -/
theorem execute_empty_forces {P : Program w C} {fuel : ℕ} {c : C} {m : Memory w} {r t : Report w}
    {bits : List Bool} (h : execute P fuel c m [] = some r) (hb : execute P fuel c m bits = some t) :
    bits = [] ∧ t = r := by
  have forced := execute_prefix_unique (suffix := bits) h hb
  exact ⟨forced.1,forced.2.symm⟩

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory agreement across online descriptor calls

The calendar, row recipe, launcher and closing worker call access the same
memory as the native source scans. Their writes end before the first level
header. In particular, a script can replay a source scan on the prepared
memory and carry its output into the next phase.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OnlineFootprint

open BurstRAM DescriptorSpace BlockPlanner Schedule SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "H" => levelStart L 0

theorem first_level : H = directoryBase L + directoryRows L * (L.shape.arity+3) := by
  simp only [levelStart, levelsBase, Nat.zero_mul, Nat.add_zero]

end CompressorRecords.OnlineFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceArrays
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width arrays for shrinking-step kernel slices

The AB bundle and each surviving supply wire are repartitioned by the same
quotient and remainder rule. Each visit reads the total from external memory
and writes one subdivision width. A surviving supply total includes the
selected payload and one selector field per repetition.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceArrays

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression
open Compression.PackingData

variable {w : ℕ}


open SliceSchedule

/-- The supply worker’s three public operands in order are the term-field coordinate, selector
width per repetition, and address for the resulting total. -/
def supplyData (coordinate selectors total : Word w) : Fin 3 → Word w :=
  ![coordinate,selectors,total]

end CompressorRecords.ShrinkSliceArrays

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

/-- Address of the current old port in one of the three input columns for bucket, rank, and
width. -/
def source (p : Fin 5 → Word w) (t : Fin 3) (i : Word w) : Word w :=
  p (t.castAdd 2)+i

/-- Represent a natural scan index as a machine word of the scatter worker's width. -/
abbrev word (j : ℕ) : Word w := Fin.ofNat _ j

variable {V H Tag L : Type} {d c n A : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (dd : P.ThickNumbering)

/-- Each old arc belongs to exactly one of the two finite fibers, numbered by
the piece order for CD and the concatenation order for DD. -/
def fiberNumber : (b : Bucket V Tag L d) → {a // bucketOf P a = b} ≃ Fin (rowLength (c := c) b)
  | .inl b => (thickEquiv P b).trans (dd b)
  | .inr b => (motifEquiv P b).trans (cd b)

/-- The arc's position in its assigned bucket under the supplied ordering of CD motifs or thick
wires. -/
def rankOf (a : Arc V H Tag L d c) : ℕ :=
  (fiberNumber P cd dd (bucketOf P a) ⟨a,rfl⟩).val

variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

/-- Absolute old-port identifier, shared by the width, rank, and owner columns. -/
abbrev arcWord (a : Arc V H Tag L d c) : Word w := word (arcs a).val

/-- Contents of the three columns consumed by the width scatter. -/
structure RankedInput (p : Fin 5 → Word w) (m : Memory w) (old : Arc V H Tag L d c → ℕ) : Prop where
  owners : ∀ a, m (source p 0 (arcWord arcs a)).val = word (bucketIndex site (bucketOf P a)).val
  ranks : ∀ a, m (source p 1 (arcWord arcs a)).val = word (rankOf P cd dd a)
  widths : ∀ a, (m (source p 2 (arcWord arcs a)).val).val = old a

end CompressorRecords.BundleWidthScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleSortedWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sorted width rows from the bounded lists of old ports

Run the global key gather, the increasing-port rank scan, and the width scatter
on their successive post-memories. The resulting thick rows give the
concatenation order used to assemble AB blocks. Motif rows give the old CD
widths in piece-number order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleWidthScatter

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData
open BundleGather BundleLists

variable {V H Tag L : Type} {n d c A w N J : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L] [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Use the original owner/width columns and the completed rank destination.
The sorted width rectangle has the same stride as the bounded lists. -/
def scatterPublic (p : Fin 6 → Word w) (dest widths sorted : Word w) : Fin 5 → Word w :=
  ![p 1,dest,widths,p 4,sorted]

end CompressorRecords.BundleWidthScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkKernelSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

section Bundle

variable {V H Tag L : Type} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c)
variable (number : P.BundleNumbering) (order : P.ThickNumbering) (width : Arc V H Tag L d c → ℕ)
variable (b : Site V Tag L × Fin d)

/-- The old array uses the rank among thick wires, the new array the rank
among CD motifs assigned to this bundle. -/
def thickWidths := orderedWidths (order b) (fun a : P.ThickFiber b => width a.1.1)
/-- AB piece widths of one bundle listed in its motif numbering, the order used to compute the
target offsets of the thick-wire slices. -/
def abWidths := orderedWidths (number b) (fun m : P.MotifFiber b => P.abWidth number width m.1)

end Bundle


end CompressorRecords.ShrinkSliceArrays

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceIndexedStarts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval frames from precomputed field starts

The sorted shrinking-bundle tables already contain field starts. Read them
directly during the pair scan, then index each positive frame at both ends.
A row occupies consecutive count cells, frames and endpoint-reference cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IndexedStarts

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SliceRAM SliceSchedule

variable {w : ℕ}

/-- Public operands for indexing the pair frames in the source and target adjacency
directories. -/
def adj (B : Word w) (m n : ℕ) : Fin 7 → Word w :=
  ![Fin.ofNat _ n,Fin.ofNat _ m,Fin.ofNat _ (B.val+m+n),B,
    Fin.ofNat _ (B.val+m+n+3*(m*n)),Fin.ofNat _ (B.val+m),Fin.ofNat _ (B.val+m+n+4*(m*n))]

/-- All offsets and incidence lists of one completed row. Its frame fields
occupy three words at each source-major pair index. -/
structure Stored (B : Word w) (old new : List ℕ) (mem : Memory w) : Prop where
  lengths : ∀ k, k < old.length*new.length →
    (mem (B.val+old.length+new.length+3*k+2)).val = (sliceAt old new k).length
  offsets : ∀ k, k < old.length*new.length → 0 < (sliceAt old new k).length →
    (mem (B.val+old.length+new.length+3*k)).val = (sliceAt old new k).sourceOffset ∧
    (mem (B.val+old.length+new.length+3*k+1)).val = (sliceAt old new k).targetOffset
  oldRows : (oldBank (adj B old.length new.length)).Represents mem
    (fun k => (sliceAt old new k).length) (· / new.length) (old.length*new.length)
  newRows : (newBank (adj B old.length new.length)).Represents mem
    (fun k => (sliceAt old new k).length) (· % new.length) (old.length*new.length)

end CompressorRecords.IndexedStarts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# All AB copy slices in the shrinking graph

Each assigned bundle receives a contiguous bank. The three native scans
clear the endpoint counts, read both existing prefix columns to write
interval frames, and link positive frames into the two endpoint directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceTable

open BurstRAM Compression Compression.PackingData BundleLists ShrinkSliceArrays
open IndexedStarts

variable {w : ℕ}

/-- The starting word address of bundle `i` in the consecutive AB banks, using the capacity for
`m` old and `n` new fields. -/
def bank (first m n i : ℕ) : Word w := Fin.ofNat _ (first+i*capacity m n)

end CompressorRecords.ShrinkABSliceTable

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Contents of the table relative to an arbitrary partially filled label vector. -/
structure Represents (initial m : Memory w) (encode : A → Word w) (order : V ≃ Fin N)
    (f : V → A) : Prop where
  labels : ∀ x, m (L.label (order x)).val = encode (f x)
  frame : ∀ z, z < L.origin ∨ L.origin + N ≤ z → m z = initial z

end WalkLayout
end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyPrepare
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing a greedy vertex record in a fresh burst call

Eight header words in external memory identify the current level's mate,
displacement and assignment arrays, its first record, and the record stride.
One finite instruction table uses the persistent vertex index to initialize_
its label, write the two header fields and emit all operand rows. It returns
the next vertex index. The public slot-number table is independent of the
graph, the current level and the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression

variable {V : Type*} {N w width d : ℕ}

/-- The eight control words for preparing a greedy record, including its first address and its
stride of two header words plus operand width. -/
def controlWords (L : WalkLayout w N width) (T : PortTables w) : List (Word w) :=
  [T.degree, T.outgoing, T.incoming, T.displacements, T.labels, T.zero, L.base 0,
    Fin.ofNat _ (2 + width)]

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyRelocated
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Greedy preparation from an active scheduler frame

The worker receives the slot numbers followed by eight current-level controls.
It loads those controls into registers and runs the shared native record writer.
Both color and tag directories use the same placement of public operands.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.Relocated

open BurstRAM BurstRAM.PrivateRAM Compression PrimedStackRAM

variable {w N width d : ℕ} {V : Type*}

/-- Control indices are those of the original greedy preparation block. -/
def controls (L : WalkLayout w N width) (T : PortTables w) (j : Fin 8) : Word w :=
  (controlWords L T).get j

/-- Public operand bank consisting of the slot numbers followed by the eight relocated walk
controls. -/
def publicWords (d : ℕ) (L : WalkLayout w N width) (T : PortTables w) :
    Fin ((d+1)+8) → Word w :=
  Fin.addCases (slotNumbers w d) (controls L T)

open scoped Fin.CommRing

end CompressorRecords.Greedy.Relocated

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedyLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The six old columns are below the beginning of the new scratch range. -/
def OldBelow (X : State a l) (T : IncidenceDirectory w) (origin : ℕ) : Prop :=
  ∀ c : Fin 6, (T.column c).val + Fintype.card X.Base * 2 ^ l * 2 ^ a ≤ origin

/-- Assemble the walker's port tables from the old incidence directory and the specified label,
zero, and displacement columns. -/
def tables (T : IncidenceDirectory w) (a : ℕ) (labels zero disps : Word w) : PortTables w :=
  { T.greedyTables a labels zero with displacements := disps }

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

/-- Both workers use the same frame throughout the two phases. -/
def publicWords (src dst zero divisor modulus : Word w) : Fin 5 → Word w :=
  ![src, dst, zero, divisor, modulus]

/-- Build the workers' shared parameters from the incidence displacement column, tag
destination, zero cell, residual-lane radix and tag radix. -/
def params (T : IncidenceDirectory w) (a g : ℕ) (dst zero : Word w) : Fin 5 → Word w :=
  publicWords T.shift dst zero (CursorRAM.encode w (2^g)) (CursorRAM.encode w (2^(Shrink.J a)))

/-- Natural address of an indexed column entry, obtained by adding its index to the base in
word arithmetic. -/
def cell (base : Word w) (i : ℕ) : ℕ := (base + (i : Word w)).val

/-- Recover the displacement's tag component by dividing by the residual radix and reducing
modulo the tag radix. -/
def extract (p : Fin 5 → Word w) (x : Word w) : Word w :=
  BinaryOp.mod.eval (BinaryOp.div.eval x (p 3)) (p 4)

/-- Report for one port visit, recording the displacement read, tag increment write, and next
cursor. -/
def row (p : Fin 5 → Word w) (i : Word w) (m : Memory w) : Report w :=
  let x := m (p 0+i).val
  ⟨[.tick, .tick, .tick, .read (p 0+i) x, .tick, .tick, .tick, .tick, .tick, .tick,
    .write (p 1+i) (extract p x), .tick, .tick], some (i+1)⟩

/-- Report of the final zero-initialization call, with one external write and return cursor
one. -/
def zeroRow (p : Fin 5 → Word w) : Report w :=
  ⟨[.tick, .tick, .write (p 2) 0, .tick], some 1⟩

/-- Reports from the actual, successively updated external memory. -/
def scan (p : Fin 5 → Word w) : ℕ → ℕ → Memory w → List (Report w)
  | _, 0, _ => []
  | i, n+1, m =>
    let r := row p (i : Word w) m
    r :: scan p (i+1) n (after m r.events)

/-- The reports for all base ports in order starting at zero, followed by the report that
initializes the zero operand. -/
def reports (p : Fin 5 → Word w) (B : ℕ) (m : Memory w) := scan p 0 B m ++ [zeroRow p]

/-- Complete native execution, memory contents, and external charge of the two phases. -/
structure Result (p : Fin 5 → Word w) (B : ℕ) (m : Memory w) : Prop where
  extractRun : let P := (extractPass.table.instantiate w p).program
    runSegment P 14 (some 0) m (List.replicate B []) = some (scan p 0 B m)
  zeroRun : let P := (zeroPass.table.instantiate w p).program
    runSegment P 5 (some 0) (after m (eventLog (scan p 0 B m))) [[]] = some [zeroRow p]
  readback : ∀ i, i < B → after m (eventLog (reports p B m)) (cell (p 1) i) = extract p (m (cell (p 0) i))
  zero : after m (eventLog (reports p B m)) (p 2).val = 0
  preserve : ∀ v, v ≠ (p 2).val → (∀ i, i < B → v ≠ cell (p 1) i) → after m (eventLog (reports p B m)) v = m v
  calls : (reports p B m).length = B+1
  cost : RAMBuckets.cost Report.probes (reports p B m) = 3*B+2
  work : ∀ r ∈ reports p B m, r.events.length ≤ 13 ∧ r.probes ≤ 2 ∧ choiceBits r.events = []

end CompressorRecords.ShrinkTagColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedyPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- A pair of actual reset-on-entry burst scans with the public parameters used
by the planner. The reader begins in exactly the memory left by preparation. -/
structure Assignment (L : WalkLayout w N width) (T : PortTables w) (G : SlotGraph V d)
    (order : V ≃ Fin N) (rows : OperandRows d) (arity n : ℕ) (m : Memory w)
    (encode : A → Word w) (label : V → A) where
  /-- Reports of preparing one operand row per old base vertex for a greedy assignment. -/
  prep : List (Report w)
  /-- Reports of the visits that read the prepared rows and write each vertex's assigned label. -/
  reads : List (Report w)
  prepRun : runSegment ((Relocated.preparePass rows).table.instantiate w
    (Relocated.publicWords d L T)).program (1 + (Relocated.prepareCode rows).length) (some 0) m
    (List.replicate N []) = some prep
  prepEnd : endState (some 0) prep = some (Fin.ofNat _ N)
  prepMemory : after m (eventLog prep) =
    L.initialMemory (fun i => rowWords T G order (order.symm i) rows) m
  prepCost : RAMBuckets.cost Report.probes prep = N * (4 + rows.length + width)
  prepLength : prep.length = N
  prepWork : ∀ r ∈ prep, r.events.length ≤ 22 + 8 * rows.length + 6 * width ∧
    r.probes = 3 + rows.length + width
  readRun : runSegment (visitMachine w arity n).program (1 + (visitCode arity n).length)
    (some (L.base 0)) (after m (eventLog prep)) (List.replicate N []) = some reads
  readEnd : endState (some (L.base 0)) reads = some (L.base N)
  readMemory : L.Represents (after m (eventLog prep)) (after (after m (eventLog prep)) (eventLog reads))
    encode order label
  readLength : reads.length = N
  readWork : ∀ r ∈ reads, r.events.length = 12 + ((4 * arity + 4) * n + 4) * n ∧
    countProbes r.events = 3 + 2 * arity * n * n

namespace Assignment

variable {L : WalkLayout w N width} {T : PortTables w} {G : SlotGraph V d} {order : V ≃ Fin N}
    {rows : OperandRows d} {arity n : ℕ} {m : Memory w} {encode : A → Word w} {label : V → A}
    (P : Assignment L T G order rows arity n m encode label)

/-- The memory containing the completed greedy assignment after row preparation and visits. -/
def post : Memory w := after (after m (eventLog P.prep)) (eventLog P.reads)

end Assignment

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The tag-projection worker's public operands, including the old incidence data and
destinations for projected tags and zero. -/
def projectionWords (T : IncidenceDirectory w) (origin n a g : ℕ) : Fin 5 → Word w :=
  ShrinkTagColumn.params T a g (CursorRAM.encode w (shiftBase origin n a)) (CursorRAM.encode w (zeroCell origin n a))

/-- The memory after scanning all old base ports to write projected displacement tags and
initialize_ the shared zero operand. -/
def projectedMemory (X : ShrinkingState a g) (T : IncidenceDirectory w) (origin : ℕ) (m : Memory w) : Memory w :=
  let n := Fintype.card X.Base
  after m (eventLog (ShrinkTagColumn.reports (projectionWords T origin n a g) (n * 2 ^ a) m))

/-- The greedy color pass's port tables, using the fresh color column, shared zero, and
original displacements. -/
def colorTables (T : IncidenceDirectory w) (origin n a : ℕ) : PortTables w :=
  tables T a (CursorRAM.encode w (colorBase origin)) (CursorRAM.encode w (zeroCell origin n a)) T.shift

/-- The offset pass's port tables, using the fresh offset column and projected tag
displacements. -/
def tagTables (T : IncidenceDirectory w) (origin n a : ℕ) : PortTables w :=
  tables T a (CursorRAM.encode w (offsetBase origin n a)) (CursorRAM.encode w (zeroCell origin n a))
    (CursorRAM.encode w (shiftBase origin n a))

/-- The report traces of all six native visits, in their memory execution order. -/
structure Run (X : ShrinkingState a g) (T : IncidenceDirectory w) (origin : ℕ) (m : Memory w) where
  room : greedyStop origin (Fintype.card X.Base) a < 2 ^ w
  old : OldBelow X T origin
  input : T.Represents X m
  tagFit : Shrink.J a ≤ w
  projection : ShrinkTagColumn.Result (projectionWords T origin (Fintype.card X.Base) a g)
    (Fintype.card X.Base * 2 ^ a) m
  /-- The executed greedy color assignment in the color walk's workspace. -/
  color : Assignment (colorLayout w origin (Fintype.card X.Base) a room)
    (colorTables T origin (Fintype.card X.Base) a) X.slots.base X.baseIndex (colorOperandRows (2 ^ a))
    1 (2 * 2 ^ a) (projectedMemory X T origin m) (fun v : Fin (Shrink.colors a) => CursorRAM.encode w v.val)
    ((orderedDyadicPacking X.slots X.baseIndex).color)
  /-- The executed tag-offset assignment using the projected displacement table after coloring. -/
  offsets : Assignment (tagLayout w origin (Fintype.card X.Base) a room)
    (tagTables T origin (Fintype.card X.Base) a) X.slots.base X.baseIndex (tagOperandRows (2 ^ a))
    4 (WalkLayout.tagCount (2 ^ a)) color.post (tagWord tagFit) ((orderedDyadicPacking X.slots X.baseIndex).offset)

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRankSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The rectangular work area for ranking old arcs

Starting at a fresh address, reserve absolute owner and key columns, a count
per bucket, two bounded ID and key rectangles, and the final absolute rank
column. The two classes of bundles share the larger CD stride.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRankSpace

open BurstRAM Compression Compression.PackingData BundleKeys BundleGather

/-- Number of bundles in each class, one for each outgoing slot of each packed site. -/
abbrev bundles (n a g : ℕ) := numBundles n a g
/-- Word count of one complete ID or gathered-key table, including the padded thick-wire rows
and the motif rows. -/
abbrev rectangle (n a g : ℕ) := (2*bundles n a g)*cap a

namespace Shape

variable (s : Shape)

/-- Number of packed outgoing ports. Each port indexes one thick-wire bucket and one motif
bucket. -/
abbrev B := bundles s.vertices s.degreeBits s.residualBits
/-- Common row stride for the two bucket families, equal to the number of CD pieces per bundle. -/
abbrev Q := cap s.degreeBits
/-- Words reserved for one rectangular table with two rows per bundle and `Q` slots per row. -/
abbrev rectangleSize := rectangle s.vertices s.degreeBits s.residualBits

/-- Base address of the bucket rows listing absolute old port IDs, directly after the count
column. -/
def ids := s.counts+2*s.B
/-- Base address of the key rows, where each key occupies the same bucket and offset as its ID
in the preceding table. -/
def gathered := s.ids+s.rectangleSize
/-- Base address of the column storing each old port's rank within its bucket, indexed by
absolute port ID. -/
def ranks := s.gathered+s.rectangleSize
/-- First free address after the rank column, marking the end of the rank arena. -/
def stop := s.ranks+s.A

variable {w : ℕ}

/-- Public words for collecting old port IDs into bucket rows, specifying the owner column,
count column, row stride and ID table along with their dimensions. -/
def collectBank (w : ℕ) : Fin 6 → Word w :=
  ![Fin.ofNat _ s.A, Fin.ofNat _ s.owner, Fin.ofNat _ (2*s.B), Fin.ofNat _ s.counts,
    Fin.ofNat _ s.Q, Fin.ofNat _ s.ids]

end Shape

end CompressorRecords.ShrinkRankSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkPlacement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Four consecutive placement columns for a shrinking pass

The two short greedy columns are indexed by old base vertex. The mate and
shift columns are indexed by old base port. The output rectangles are
indexed by all old sites. These separate extents allow the four rectangles
to begin immediately after the old directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkPlacement

open BurstRAM Compression PrimedStackRAM ShrinkRAM

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w)
local notation "N" => Fintype.card X.Base
local notation "S" => N*2^(packingLaneBits a g)
local notation "D" => (2:ℕ)^a
local notation "C" => Shrink.colors a
local notation "J" => Shrink.J a

/-- The fourteen public placement operands, including radices, layout choice, old incidence and
greedy data, and four output column bases. -/
def bank (color offset : Word w) (base : ℕ) (layout : Bool) : Fin 14 → Word w :=
  ![word w (2^g), word w (2^J), word w D, word w (2^C), word w (C-1),
    if layout then 1 else 0, color, offset, T.baseOut,T.shift,
    word w (base+0*S),word w (base+1*S),word w (base+2*S),word w (base+3*S)]

end CompressorRecords.ShrinkPlacement

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkWidthArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Widths and field starts in the shrinking arena

Scatter the widths of the ranked old ports, scan the two sorted row families,
and split the thick totals into balanced AB pieces. All four workers run in
sequence on a fresh arena after the rank and incidence directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkWidthArena

open BurstRAM PrimedStackRAM Compression Compression.PackingData BundleKeys
open scoped Classical

variable {w a g : ℕ} (X : State a (packingLaneBits a g))

variable (T : IncidenceDirectory w) (q : Fin 6 → Word w) (dest : Word w) (start : ℕ)

/-- Public words for scattering old port widths into sorted bundle rows, giving the owner,
rank, and old-width columns, row stride, and output base. -/
def scatterBank : Fin 5 → Word w :=
  BundleWidthScatter.scatterPublic q dest T.width (Fin.ofNat _ start)

end CompressorRecords.ShrinkWidthArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical input to term selection at a shrinking level

Starting from the old incidence directory, run the two greedy assignments, a
preliminary layout, arc classification and ranking, width sorting, and both
prefix constructions. The preliminary layout places thin sites at their bundle
source. The thick-wire and CD assignments computed before term selection
depend only on the two thickness flags, the old slot, and the assigned bundle.

The report lists in the execution begin with the memory produced by their
predecessors. All counters needed by the list pass are explicitly cleared.
The original directory, the greedy colors and offsets, and the preliminary
placement records remain readable alongside the sorted AB and CD inputs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression PrimedStackRAM BundleKeys ShrinkRankSpace

variable {w a g : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "N" => Fintype.card X.Base

/-- The start of the preliminary old-site placement columns, immediately after the greedy
workspace. -/
def placementBase := GreedyArena.greedyStop start N a
/-- The start of the bundle classification and ranking arena, immediately after the preliminary
placement columns. -/
def rankBase := ShrinkPlacement.stop X (placementBase X start)
/-- The layout of bucket, key, count, identifier, gathered-key, and rank storage for the old
ports. -/
abbrev plan := ShrinkRankArena.shape X (rankBase X start)
/-- The start of the sorted width and prefix tables following the bundle ranking arena. -/
def widthBase := (plan X start).stop
/-- The exclusive end of the deterministic shrinking-input arena, including width rectangles
and bundle totals. -/
def stop := widthBase X start+6*((plan X start).B*(plan X start).Q)+2*(plan X start).B

/-- The preliminary placement worker's operands, using the greedy color and offset columns and
the layout that assigns thin sites to their bundle source. -/
def placementBank := ShrinkPlacement.bank X T
  (ShrinkRAM.word w (GreedyArena.colorBase start))
  (ShrinkRAM.word w (GreedyArena.offsetBase start N a)) (placementBase X start) false

end CompressorRecords.ShrinkInput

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

variable {V H Tag L : Type} {d c n : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]

/-- All dense addresses are used once. Recovering a motif from a dense index
recovers both its absolute bundle and its sorted piece number. -/
def denseIndex (P : PackingData V H Tag L d c) (site : Site V Tag L ≃ Fin n) (cd : P.BundleNumbering) :
    P.Motif ≃ Fin ((n*d)*pieceCount d c) :=
  ((Equiv.sigmaFiberEquiv P.bundle).symm.trans (Equiv.sigmaEquivProdOfEquiv cd)).trans
    (((portIndex site).prodCongr (Equiv.refl _)).trans finProdFinEquiv)

variable {a g N : ℕ} (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin N)

local notation "P" => orderedDyadicPacking G order
local notation "J" => Shrink.J a
local notation "sites" => Shrink.packedIndex (a := a) (g := g) order

/-- The compact role-table identifier in the exact order of the slot compiler. -/
abbrev absoluteIndex := Slots.oldArcIndex P order (bitWordFinEquiv J) (bitWordFinEquiv g)

/-- Contents of every dense cell, including the complete inverse enumeration. -/
def Directory (cd : (P).BundleNumbering) (denseBase : Word w) (final : Memory w) : Prop :=
  ∀ i, (final (denseBase.val+i.val)).val =
    (absoluteIndex G order ((denseIndex P sites cd).symm i).1).val

end CompressorRecords.MotifAbsolute

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical AB/CD demand inputs of a shrinking pass

The balanced AB pieces and the original CD widths are stored in distinct
rectangles. The paired gather visits their common bundle and rank. Its
two output cells form the exact input to the six-party term reader.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermInputs

open Compression Compression.PackingData BurstRAM

variable {w : ℕ}

section Packed

variable {V H T L : Type} {n d c : ℕ}
variable [AddCommGroup H] [AddCommGroup T] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype T] [Fintype L]
variable [DecidableEq V] [DecidableEq T] [DecidableEq L]
variable (P : PackingData V H T L d c) (site : Site V T L ≃ Fin n) (old : Arc V H T L d c → ℕ)
variable (cd : P.BundleNumbering)

/-- The dense scan order is the CD ordinal used at both AB endpoints.
Cell zero holds the balanced AB width and cell one the original CD width. -/
def Pairs (dense : BurstRAM.Word w) (mem : Memory w) : Prop :=
  ∀ m : P.Motif, let j := (ShrinkMotifOrder.number P cd site m).val
    (mem (dense.val+2*j)).val = P.abWidth cd old m ∧ (mem (dense.val+2*j+1)).val = old m.val

end Packed

section State

variable {a g : ℕ} (X : State a (packingLaneBits a g))
open scoped Classical

/-- Number of CD motifs in the input state's packing data. -/
abbrev motifCount := Fintype.card X.packingData.Motif

/-- The two shrinking demand widths for the motif at a given dense physical ordinal. -/
noncomputable abbrev demand (j : Fin (motifCount X)) :=
  X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth (ShrinkMotifOrder.entries X j)

/-- The memory readback that identifies dense demand pairs with their actual motifs and packing
widths in this state. -/
noncomputable abbrev statePairs (dense : BurstRAM.Word w) (mem : Memory w) :=
  Pairs X.packingData (Shrink.packedIndex X.baseIndex) X.packingWidth X.shrinkNumber dense mem

end State

end CompressorRecords.ShrinkTermInputs

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Passing the sorted shrinking graph to the next compressor state

The graph used by `State.shrinkNext` uses the same current base index, binary
tag index, subdivisions and common layout as the native slot builder. Its
base-arc numbers are exactly the ordinary port numbers in the shared
incidence directory. A scatter of the forward base table constructs the
inverse at the same numerical indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {a b g w : ℕ}
  {δ factor : ℝ}
  {k : Type*}
  [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.instDecidableEqBase_p0
/-- The layout with lower group energy for the selected term's widths, choosing the false
layout on a tie. -/
noncomputable abbrev selectedLayout :=
  chosenLayout (equalArcMass (Position X.Base (BitWord a) (BitWord (packingTagBits (2^a))) (BitWord g) (2*2^a+1)) (2^a))
    (fun e ↦ (relativeMass e : ℝ)) (X.packingData.termWidths B X.shrinkNumber X.packingWidth sel)

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceSweep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning the shrinking supply rows

Each dense term contributes four surviving rows. The width cells use the
absolute old CD arc number. The interval frames use the dense term number.
The total cell immediately precedes each row's private interval workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression SliceSchedule ShrinkSliceArrays

variable {w : ℕ}

/-- Per-row physical ports of the surviving slice schedule. -/
structure Row (w : ℕ) where
  /-- Address of the selected term record supplying the surviving width for this motif and
  role. -/
  term : Word w
  /-- The supply worker receives the selected layout and role coordinate, the selector width,
  and the address of the total. -/
  supply : Fin 3 → Word w
  /-- Number of subdivisions into which this surviving supply width is split. -/
  count : Word w
  /-- First output address for the subdivision widths of this old arc and role. -/
  dst : Word w
  /-- First address of the interval descriptor workspace for this dense motif and role. -/
  bank : Word w

/-- The cell where the supply worker writes the selected role's total width before subdivision. -/
def Row.total (r : Row w) := r.supply 2

/-- Readout and frame information for one completed row. The terminal memory
of its interval pass supplies the values inside that row's descriptor bank. -/
structure Image (r : Row w) (width : ℕ) (out : Memory w) : Prop where
  total : (out r.total.val).val = width
  widths : ∀ j : Fin r.count.val, (out (r.dst.val+j.val)).val = splitWidth width r.count.val j
  descriptors : ∃ before stored, Stored r.bank [width] (List.ofFn (splitWidth width r.count.val)) before stored ∧
    ∀ x, r.bank.val ≤ x → x < stop r.bank.val 1 r.count.val → out x = stored x

variable {ι : Type*}


variable {n A : ℕ}

/-- The dense term rectangle precedes the absolute-ID width rectangle.
Interval records follow in dense order, leaving the term rows read-only. -/
structure Allocation (w n A : ℕ) where
  /-- First address of the selected term records, stored in dense motif order. -/
  termBase : ℕ
  /-- Reserved word count between consecutive dense term records. -/
  termStride : ℕ
  /-- First address of the surviving-width table indexed by absolute old arc and supply role. -/
  widthBase : ℕ
  /-- Injectively map a dense motif ordinal to its absolute old CD arc number for locating its
  widths. -/
  absolute : Fin n ↪ Fin A
  /-- The subdivision count assigned to each of the four supply roles. -/
  subdiv : Fin 4 → ℕ
  /-- Selector-bit count supplied to the worker when it reads a selected term's supply
  coordinate. -/
  selectors : Word w
  /-- The selected layout side used to choose the four supply coordinates from each term. -/
  layout : Bool

namespace Allocation

variable (D : Allocation w n A)

/-- Words reserved for a surviving-width row, using the sum of the four role subdivision
counts. -/
def stride := ∑ t, D.subdiv t
/-- Words reserved for each dense role's total and interval workspace, five plus seven times
the width-row stride. -/
def recordStride := 5+7*D.stride
/-- Exclusive end of all absolute arc/role width rows and starting address for the dense
interval records. -/
def widthEnd := D.widthBase+(A*4)*D.stride
/-- Exclusive end of the full allocation, after the width table and all dense motif/role
interval records. -/
def last := D.widthEnd+(n*4)*D.recordStride

/-- Flatten the absolute old arc number and role into a single index of the width table. -/
def absoluteKey (i : Id n) : Fin (A*4) := finProdFinEquiv (D.absolute i.1,i.2)
/-- Starting address of the selected term at a given dense motif ordinal. -/
def termStart (i : Fin n) := D.termBase+i.val*D.termStride
/-- Starting address of the surviving widths for the given motif's absolute old arc and role. -/
def widthStart (i : Id n) := D.widthBase+(D.absoluteKey i).val*D.stride
/-- Starting address of the total and interval workspace for a given dense motif and role. -/
def recordStart (i : Id n) := D.widthEnd+(denseKey i).val*D.recordStride

/-- Term records have room for ten fields and precede the widths, all roles have positive
subdivisions, and the allocation and eight supply coordinates fit in words. -/
structure Fits : Prop where
  termStride : 10 ≤ D.termStride
  terms : D.termBase+n*D.termStride ≤ D.widthBase
  positive : ∀ t, 0 < D.subdiv t
  room : D.last < 2^w
  roles : 8 < 2^w

/-- Build the physical operands for a motif/role sweep, placing its total first in the dense
record and its interval workspace immediately afterward. -/
def row (i : Id n) : Row w :=
  let total := Fin.ofNat _ (D.recordStart i)
  ⟨Fin.ofNat _ (D.termStart i.1),supplyData (Fin.ofNat _ (D.layout.toNat*4+i.2.val)) D.selectors total,
    Fin.ofNat _ (D.subdiv i.2),Fin.ofNat _ (D.widthStart i),Fin.ofNat _ (D.recordStart i+1)⟩

end Allocation

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermSelection
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shrinking choices from the physical balanced and original wire widths

The gather and the fused term verifier run on successive memory states.
Their successful streams biject with the actual six-party terms at the
packed CD motifs. Grid, repetition and payload words remain available at
the same dense ordinal for scoring and interval subdivision.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermSelection

open Compression Compression.PackingData MotifGrid MotifBlocks MotifConversion ShrinkMotif BurstRAM
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- The first header address of the actual CD occurrence's term. -/
noncomputable def rowBase (term : BurstRAM.Word w) (stride : ℕ) (m : X.packingData.Motif) : BurstRAM.Word w :=
  Fin.ofNat _ (term.val+(ShrinkMotifOrder.stateNumber X m).val*stride)

/-- The term worker's four public words, specifying the dense demand base, two demand fields
per motif, the term base and the term-record stride. -/
def addr (dense term : BurstRAM.Word w) (stride : ℕ) : Fin 4 → BurstRAM.Word w :=
  ![dense.val, 2, term.val, stride]

end CompressorRecords.ShrinkTermSelection

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkInputTerms
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selecting shrinking terms from a completed graph-input pass

The first free cell of the input construction is the dense demand head.
The next two cells per motif hold the AB/CD pair, followed by one strided
term descriptor per motif. The reports consume exactly the original
shrinking choices. Every cell of the completed graph-input arena survives
both scans, including its incidence directory, colors, offsets and old
field starts.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression Compression.PackingData ShrinkRankSpace MotifGrid MotifBlocks ShrinkMotif
open scoped Classical

variable {w a g : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ)

local notation "B" => ShrinkTermSelection.bundles X
local notation "Q" => ShrinkTermSelection.ranks a
local notation "N" => B*Q

/-- Base address of the dense two-word demand pairs, immediately after the shrinking input
workspace. -/
abbrev demandHead := ShrinkRAM.word w (stop X start)
/-- Base address of the term descriptors, immediately after one dense AB/CD demand pair per
motif. -/
abbrev termHead := ShrinkRAM.word w (stop X start+2*N)
/-- Exclusive end of the descriptor array, allowing one row of the given stride after each
motif's demand pair has been allocated. -/
def termEnd (stride : ℕ) := stop X start+2*N+N*stride

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete surviving width and slice tables of one shrinking step

The dense CD order is the assigned bundle followed by the relative-key rank.
Every role of every chosen CD term runs once. The next slot directory can
read all surviving widths from the same final external memory by absolute
arc number and subdivision.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData
open ShrinkSliceArrays Allocation SliceSchedule MotifBlocks MotifGrid MotifConversion
open MotifDemandPadding ShrinkMotif

variable {w d c n N J nL : ℕ} {V H Tag L : Type}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (site : Site V Tag L ≃ Fin n)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

local notation "M" => (n*d)*pieceCount d c
local notation "A" => Slots.oldBaseArcCount N J d c * nL
local notation "order" => ShrinkMotifOrder.number P cd site
local notation "arc" => Slots.oldArcIndex P vertices tags lanes

/-- Convert a dense motif ordinal into its absolute surviving-slot source
identifier. The native dense-to-absolute table stores this embedding. -/
def absolute : Fin M ↪ Fin A where
  toFun i := arc ((order).symm i).val
  inj' := (arc).injective.comp (Subtype.val_injective.comp (order).symm.injective)

variable (T : Allocation w ((n*d)*pieceCount d c) (Slots.oldBaseArcCount N J d c * nL))
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable {K : Type*} [_root_.Field K] {factor : ℝ}
variable (F : FixedBlock K demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (old : Arc V H Tag L d c → ℕ)
variable (choice : ∀ m : P.Motif, P.ShrinkChoice cd old F m)

/-- The surviving width of a particular dense motif and supply role for the stored term choice
and selected layout. -/
noncomputable def selected (i : Id M) : ℕ := P.termWidths F cd old choice ((order).symm i.1) T.layout i.2

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval tables of an admitted shrinking branch

The surviving sweep reads the physical term rows emitted by the fused term
verifier in precisely its dense bundle order. The source bits and rounded
pieces needed for AB slicing come from the other columns of that same
post-memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM Compression MotifGrid MotifBlocks MotifConversion ShrinkMotif
open scoped Classical

variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "M" => ((Fintype.card X.Base*(2^(Shrink.J a)*2^g))*2^a)*PackingData.pieceCount (2^a) (Shrink.colors a)
local notation "A" => Slots.oldBaseArcCount (Fintype.card X.Base) (2^(Shrink.J a)) (2^a) (Shrink.colors a) * 2^g

/-- Place the width rectangle and the dense interval banks after the term
rows. Use the exact common surviving layout selected by the energy comparison. -/
noncomputable def selectedAllocation (s : X.ShrinkSelection F) (term : Word w) (stride widthBase : ℕ)
    (subdiv : Fin 4 → ℕ) : Allocation w M A where
  termBase := term.val
  termStride := stride
  widthBase := widthBase
  absolute := absolute X.packingData X.shrinkNumber sites X.baseIndex (bitWordFinEquiv (Shrink.J a)) (bitWordFinEquiv g)
  subdiv := subdiv
  selectors := Fin.ofNat _ F.selectorBits
  layout := X.packingData.shrinkTermLayout F X.shrinkNumber X.packingWidth s

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width lookup on the sorted shrinking output

The split array is indexed by original old arc (including its lane), role-edge
type, and local subdivision. The canonical outgoing array is indexed by the new
site and its local slot. The two lookups refer to the same selected motif.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotWidthScan

open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule BurstRAM PrimedStackRAM

variable {V H Tag L : Type} {d c N J nL degree pad w : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- The chosen widths in the contiguous old-arc/type/subdivision rows. -/
def SplitRows (oldWidth : P.Motif → Fin 4 → ℕ) (base : ℕ) (m : Memory w) : Prop :=
  ∀ i : Id P.Motif subdiv,
    m (base + (((oldArcIndex P vertices tags lanes i.2.1.val).val*4+i.1.val)*(∑ t,subdiv t)+i.2.2.val)) =
      Fin.ofNat _ (splitWidth (oldWidth i.2.1 i.1) (subdiv i.1) i.2.2)

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected shrinking state's canonical width column

The graph and slot order read by the width writer are those used in the
selected compression branch. The old-arc-indexed split words are mapped to
the outgoing ports of the next state in its stored base order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {a b g w : ℕ}
  {δ factor : ℝ}
  {k : Type*}
  [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.instDecidableEqBase_p1
/-- Width of the specified motif role edge in the selected term and layout before division into
surviving slots. -/
noncomputable abbrev branchWidth (m : X.packingData.Motif) (t : Fin 4) :=
  X.packingData.termWidths B X.shrinkNumber X.packingWidth sel m (selectedLayout X B sel) t

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocation of a selected shrinking pass

Place the surviving width rectangle beyond the current role table, term
rows and retained directories. Dense interval records follow that rectangle.
The slot constructor then uses fresh consecutive heads for roles, cyclic
successors, subdivision counts and the ordered-slot workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion SlotLevel ShrinkSlots
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkSliceSweep

variable {a b g w : ℕ} (X : State a (packingLaneBits a g))

/-- Number of motif descriptors in the shrinking output allocation, one per numbered piece of
each packed-site bundle. -/
abbrev motifCount := ((Fintype.card X.Base*(2^(Shrink.J a)*2^g))*2^a)*pieceCount (2^a) (Shrink.colors a)
/-- Number of old arcs in absolute role-table order, used to size the four-word role records. -/
abbrev absoluteCount := DemandRAM.absoluteCount X

/-- First address available for surviving width data, taken after the term rows, old-arc role
records and all retained directories. -/
def widthBase (term stride role retained : ℕ) :=
  max (term+motifCount X*stride) (max (role+4*absoluteCount X) retained)

/-- Start of the ordered-slot allocation after reserving the surviving width rectangle and the
per-motif interval records for every subdivision. -/
def slotsBase (width : ℕ) (s : Shape) :=
  let sum := ∑ i, s.subdivisions i
  width+(absoluteCount X*4)*sum+(motifCount X*4)*(5+7*sum)

/-- Compute the slot-constructor table bases for this level after allocating its surviving
width and interval records. -/
def slotHeads (term stride role retained : ℕ) :=
  let s := levelShape (b := b) X
  heads s role (slotsBase X (widthBase X term stride role retained) s)

/-- Exclusive end of the shrinking output allocation, including the slot constructor's
workspace at this level. -/
def stop (term stride role retained : ℕ) :=
  finish (levelShape (b := b) X) (slotHeads (b := b) X term stride role retained)

variable {k : Type*} [_root_.Field k] {factor δ : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (sel : X.ShrinkSelection F) (term : Word w) (stride role retained : ℕ)

/-- Allocate the selected term's surviving widths and slice records using its actual
subdivision counts and the space after the retained data. -/
abbrev splitBank :=
  selectedAllocation F X sel term stride (widthBase X term.val stride role retained) (levelShape (b := b) X).subdivisions

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordered resident hidden fields and maps of a shrinking history node

Each dense motif/type or motif/party ordinal is appended exactly once to its
packed owner. Reading the resulting row recovers the same restricted order
as the mathematical parser, including occurrences sharing a motif or owner.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHistoryRows

open Compression Compression.PackingData BurstRAM PrimedStackRAM PairSimulation.LocalHistory PairSimulation.TraversalRows
open scoped Classical Fin.CommRing

variable {I J : Type} [Fintype I] [DecidableEq J] {w : ℕ}

/-- The four or six low-order role digits remain part of the stored identifier. -/
structure Directory (old : Order I) (next : Order J) (place : I → J) (p : Fin 6 → Word w)
    (mem : Memory w) : Prop where
  count (v : J) : (mem ((p 3).val+(next.entries.symm v).val)).val = (residents old place v).length
  idAt (v : J) (j : Fin (residents old place v).length) :
    mem ((p 5).val+(next.entries.symm v).val*(p 4).val+j.val) = siteWord w old ((residents old place v).entries j).val

open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

variable {a g : ℕ} (X : State a (packingLaneBits a g))

/-- Enumerate the four hidden field types of each motif in the shrinking motif order. -/
abbrev hiddenOrder := (shrinkMotifOrder X).prod (Order.fin 4)
/-- Enumerate the six map parties of each motif in the shrinking motif order. -/
abbrev mapOrder := (shrinkMotifOrder X).prod (Order.fin 6)

/-- The enumeration of packed owners used to index the shrinking history's resident rows. -/
def packedOrder : Order ((X.Base × BitWord (Shrink.J a)) × BitWord g) :=
  ⟨ShrinkPreimages.newCount X,(Shrink.packedIndex X.baseIndex).symm.trans packedSiteEquiv⟩

end CompressorRecords.ShrinkHistoryRows

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Workspace for the shrinking history's two resident directories

The absorbed-field records start after the chosen placement's child rows.
The map records follow them. Each stores one owner word and one ordered
row word per occurrence, and one counter per packed site.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentLayout

open BurstRAM Compression Compression.PackingData PrimedStackRAM
open PairSimulation.LocalHistory ShrinkHistoryRows
open scoped Fin.CommRing Classical

namespace Layout

/-- Six public collector operands in order, occurrence count, owner base, site count, count
base, row capacity and row base. -/
def params (L : Layout) (a : ℕ) (maps : Bool) (w : ℕ) : Fin 6 → Word w :=
  ![(L.size maps : Word w),(L.owner maps : Word w),(L.sites : Word w),
    (L.counts maps : Word w),(rowCapacity a maps : Word w),(L.rows maps : Word w)]

end Layout

end CompressorRecords.ShrinkResidentLayout

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScriptWindow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- A decomposition of the script block around a specified contiguous list of visits. -/
structure Window (A : Script) (visits : List Visit) where
  /-- Visits in the block preceding the first occurrence in the window. -/
  before : List Visit
  /-- Visits in the block following the window. -/
  after : List Visit
  block : A.block = before ++ visits ++ after

namespace Window

variable {A : Script} {visits : List Visit} (W : Window A visits)

/-- Index of a window occurrence in the block, obtained by skipping its preceding visits. -/
def position (i : Fin visits.length) : Fin A.block.length :=
  ⟨W.before.length+i.val,by rw [W.block]; simp only [List.length_append]; have := i.isLt; omega⟩

/-- Index of a window occurrence in the whole script, including the initialization prefix. -/
def index (i : Fin visits.length) : Fin A.size := (W.position i).natAdd A.initial.length

end Window
end BlockPlanner

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorExecutionCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The block calendar of the actual mathematical compression execution

The initial cursor network undergoes shrinking at indices zero through
the last shrinking index, followed by one refresh, on every completed block.
Dependent bind and the intermediate degree casts preserve the chronological
order. The schedule also identifies the active pass before choosing a term,
which matters when that selector has no admitted term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ExecutionCalendar
open Compression
open _root_.OAI.Computability.VPVNP.CompressorRecords (bindOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (idOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.seq)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.reindex)
open _root_.OAI.Computability.VPVNP.CompressorRecords (shrinkOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (refreshOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (prefixOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (blockOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (repeatOrigins)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

/-- Read the calendar label from the origin of a concrete state pass. -/
def kind {a g b n : ℕ} {X : State a g} {p : StatePass R X b n} : PassOrigin B f hf p → Phase
  | .shrink i _ _ => .shrink i.val
  | .refresh _ => .refresh

/-- Follow the prescribed schedule on every choice, including the next
row's phase on branches for which no later full path exists. -/
def Follows {a g b n : ℕ} {X : State a g} :
    (E : StateExecution R b n X) → PassOrigins B f hf E → List Phase → Prop
  | .done _, _, phases => phases = []
  | .more _ _, _, [] => False
  | .more _ tail, origin, s::ss => kind origin.1 = s ∧ ∀ i, Follows (tail i) (origin.2 i) ss

theorem bind {a g b n b' n' : ℕ} {X : State a g} (E : StateExecution R b n X)
    (tail : (z : E.Choices) → StateExecution R b' n' (E.finalState z))
    (o : PassOrigins B f hf E) (ot : ∀ z, PassOrigins B f hf (tail z))
    (ss ts : List Phase) (first : Follows E o ss) (rest : ∀ z, Follows (tail z) (ot z) ts) :
    Follows (E.bind tail) (bindOrigins B f hf E tail o ot) (ss++ts) := by
  induction E generalizing ss with
  | done =>
    change ss = [] at first
    subst ss
    exact rest ()
  | more p next ih =>
    cases ss with
    | nil => exact first.elim
    | cons s ss => exact ⟨first.1,fun i => ih i _ (o.2 i) _ ss (first.2 i) (fun z => rest ⟨i,z⟩)⟩

variable {a b l d : ℕ} {μ : ℝ}

abbrev ProcedureFollows {P : Procedure R a b l d μ}
    (o : ProcedureOrigins B f hf P) (ss : List Phase) : Prop :=
  ∀ g n h X, Follows (P.run g n h X) (o g n h X) ss

theorem reindex {a' b' l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ} {o : ProcedureOrigins B f hf P}
    {ha : a = a'} {hb : b = b'} {hl : l = l'} {hd : d = d'} {hμ : μ = ν}
    {ss : List Phase} (h : ProcedureFollows o ss) :
    ProcedureFollows (ProcedureOrigins.reindex B f hf o (ha := ha) (hb := hb) (hl := hl) (hd := hd) (hμ := hμ)) ss := by
  subst a' b' l' d' ν
  exact h

theorem id (a : ℕ) : ProcedureFollows (idOrigins B f hf a) [] := by
  intro g n h X
  have hn : n = g := h.trans (Nat.zero_add g)
  subst g
  rfl

end CompressorRecords.ExecutionCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedDirectoryHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placement directories in the final memory of a selected branch

A pass publishes its preimage arrays and input-header fields in its own
level and advances the successor's DFS base and role. Replaying subsequent
passes preserves the completed levels, including the occurrence-specific
directory of each selected term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedDirectoryHistory

open BurstRAM Compression DescriptorSpace PairSimulation.LocalHistory
open PairSimulation.TraversalRows PairSimulation.TraversalRoles
open scoped Fin.CommRing

variable {w : ℕ} {k A : Type*} [_root_.Field k] [CommRing A] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → A) (hf : B.IsSolution f)
/-- The input layer followed by the actual output layers in the accumulated branch. -/
noncomputable def layers (initial : TaggedLayer) (past : List (SelectedLevel B f hf)) : List TaggedLayer :=
  initial :: past.map fun v => ⟨levelLayer B f hf v,tagLevel B f hf v⟩

/-- Cardinality of the state where the next physical pass starts. -/
noncomputable def currentCount (initial : TaggedLayer) (past : List (SelectedLevel B f hf)) : ℕ :=
  ((layers B f hf initial past)[past.length]'(by simp [layers])).layer.count

open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

end CompressorRecords.SelectedDirectoryHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedPayloadHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining the data of each selected pass for native site reads

The completed pass owns all the tables of its input level. Its selected
output graph lives in the successor incidence bank. Later passes can
replace the successor scalars and scratch tables while preserving that
bank. Each stored occurrence keeps the memory image in which its physical
parser data was produced and an agreement on both regions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPayloadHistory

open BurstRAM Compression DescriptorSpace SourceTransport
variable {w : ℕ} {k A : Type*} [_root_.Field k] [CommRing A] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → A) (hf : B.IsSolution f)

/-- Pointer words and the packed canonical incidence of an input graph.
Scratch begins at the exclusive end of this range. -/
def GraphCells (L : Layout) (j x : ℕ) : Prop :=
  levelStart L j+L.shape.scalarFields ≤ x ∧ x < arrayBase L j

/-- All the producing level's fields, plus the pointer and incidence bank
of the state produced by that pass. -/
def Cells (L : Layout) (i x : ℕ) : Prop :=
  (levelStart L i ≤ x ∧ x < levelStart L (i+1)) ∨ GraphCells L (i+1) x

/-- A predicate describing the physical parser data of an actual selected
pass, with its chronological index available to compute physical addresses. -/
abbrev Data := ℕ → SelectedLevel B f hf → Memory w → Prop

/-- Store actual producing memory images, preserving the physical words
needed to recover each pass's data in the terminal memory. -/
def Past (L : Layout) (data : Data (w := w) B f hf) (past : List (SelectedLevel B f hf)) (m : Memory w) : Prop :=
  ∀ i : Fin past.length, ∃ source, data i.val past[i] source ∧ Agree (Cells L i.val) source m

end CompressorRecords.SelectedPayloadHistory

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

/-- Script indices of the window's visits, listed in occurrence order. -/
def indices := List.ofFn W.index

end CompressorRecords.BlockPlanner.Window

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyVisitWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

abbrev n := Fintype.card X.Base
abbrev L := colorLayout w z (n (X := X)) a r.room
abbrev K := tagLayout w z (n (X := X)) a r.room

/-- Exclusive cursor bound for the stage, expressed as a row count or the address past the
final walk record. -/
def stop : Stage → Word w
  | .extract => ((n (X := X) * 2^a : ℕ) : Word w)
  | .zero => 1
  | .colorPrepare | .tagPrepare => (n (X := X) : Word w)
  | .colorRead => (L r).base (n (X := X))
  | .tagRead => (K r).base (n (X := X))

/-- Private instruction budget for one worker call of the given greedy stage and degree
exponent. -/
def fuel (a : ℕ) : Stage → ℕ
  | .extract => 14
  | .zero => 5
  | .colorPrepare => 1 + (Relocated.prepareCode (colorOperandRows (2^a))).length
  | .tagPrepare => 1 + (Relocated.prepareCode (tagOperandRows (2^a))).length
  | .colorRead => 1 + (visitCode 1 (2*2^a)).length
  | .tagRead => 1 + (visitCode 4 (WalkLayout.tagCount (2^a))).length

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedFinish
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the selected term and its complete preimage directory

The new arrays are allocated after the old-arc role table. Clearing the
counts and appending children therefore preserves the chosen term, layout,
placement and role records at their original addresses.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedFinish

open Compression BurstRAM ShrinkMotif SelectedArena
open PairSimulation.LocalHistory PairSimulation.TraversalRows
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable (term stride selectors : Word w) (p₀ : Fin 14 → Word w) (s : SelectedScore.Selection B X)
variable (mem : Memory w)

/-- The Boolean shrink layout selected for all motifs by comparing their aggregate supply
energies for the given term choices. -/
abbrev chosen := X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth s
end CompressorRecords.SelectedFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeChildHeader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading a placement row and the old layer's parameter directory

The popped descriptor supplies a child-list pointer and count. A seven-word
directory supplies the geometry of the old descriptors, the private argument
arena, and the inverse-incidence and width columns. These words are read
once before the child scan enters its loop.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildHeader

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w p r k : ℕ}

/-- The directory words, in their stored order. -/
structure Fields (w : ℕ) where
  /-- External address of the first descriptor row in the older layer. The child scan subtracts
  this address from the child's row address to recover its offset. -/
  olderBase : Word w
  /-- Distance in words between successive older-layer descriptor rows. Dividing a row offset
  by this stride gives the child's site ordinal. -/
  stride : Word w
  /-- Number of outgoing slots per older-layer site. Multiplying the site ordinal by this
  degree gives the index of its first port. -/
  degree : Word w
  /-- Base address of the private arena where the child scan stores guessed half-wire
  arguments. -/
  argumentStart : Word w
  /-- Distance in private words between argument buffers indexed by consecutive node addresses.
  A child at address `node` uses the buffer at `argumentStart + node * argumentStride`. -/
  argumentStride : Word w
  /-- Base address of the inverse-incidence table. At an incoming port, this table gives the
  source port whose wire width the scan needs. -/
  actualIn : Word w
  /-- Base address of the wire-width table indexed by actual outgoing ports. Each width tells
  the scan how many argument bits to guess for that wire. -/
  width : Word w

/-- Seven words in the order read by the child scan. They contain the descriptor base and
stride, degree, private argument base and stride, inverse-incidence base, and width-table
base. -/
def Fields.words (f : Fields w) : Fin 7 → Word w :=
  ![f.olderBase, f.stride, f.degree, f.argumentStart, f.argumentStride, f.actualIn, f.width]

/-- The seven directory words occupy consecutive external memory cells beginning at `base`,
using word-address arithmetic. -/
def Fields.Stored (f : Fields w) (m : Memory w) (base : Word w) : Prop :=
  ∀ j : Fin 7, m (base + (j.val : Word w)).val = f.words j

end PairSimulation.NodeArguments.ChildHeader

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairPendingArguments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pending arguments of the depth-first native hook

The node address indexes a private argument interval. Writing a batch of
child half-wires establishes their exact bit values, preserves distinct
pending siblings, and leaves the DFS stack below the scratch boundary.
The row traversal then propagates the local hook's input invariant through
all visited addresses, including prefixes that reject.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments

open BurstRAM BurstRAM.PrivateRAM DFS
open scoped Fin.CommRing

variable {w endAddr : ℕ}

/-- Extend the typed scratch to the full private word space solely for
expressing native stores above the stack boundary. -/
def rawScratch (s : Scratch w endAddr) (a : Word w) : Word w :=
  if h : endAddr ≤ a.val then s ⟨a,h⟩ else 0

/-- States that each addressed scratch word of the packet equals the machine-word encoding of
the corresponding bit, beginning at the node’s arena base. -/
def Packet.Stored (q : Packet) (A : Arena) (s : Scratch w endAddr) : Prop :=
  ∀ i : Fin q.bits.length, rawScratch s ((A.base q.node + i.val : ℕ) : Word w) =
    PrivateFields.bitValue w q.bits[i.val]

end PairSimulation.NodeArguments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationVertexJobs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local choices and exponent increments in DFS visit order

For a fixed final vertex and a choice in its expansion, each descriptor
visit consumes the old half-wire choices and the local kernel choices
once. Its children then use those very half-wires. Splitting the binary
stream this way aligns the row addresses with native depth-first traversal
and the local parameter increments with the final vertex's monomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel CompressorRecords Compression DFS
open scoped Classical

variable {A : Type*} [CommRing A] {L : Type} [Fintype L] {κ : L → A} {N Y : Network}

/-- The old halves of every child and the local kernel assignment in the
same order in which the push reader consumes them. -/
noncomputable def TermParsers.nodeBits {t : Term A N} (r : TermParsers κ t) (v : t.output.Site)
    (a : Placed t.place N.Half v) (z : t.output.Half v) (x : (r.witness v a z).Choice) : List Bool :=
  (fiber t.place v (r.order.children v) (fun u => half N u (r.order.outgoing u) (r.order.incoming u) r.payload)).encode a ++
    (r.read v a z).encode x

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeChildStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The complete child argument stage of a native parent visit

The header loads the actual list and the old layer's incidence directory. The
fixed child loop consumes precisely the placed old halves before entering the
local kernel routine. The same computation preserves the remaining tape,
stack cells, and packets already prepared for other pending sites.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildScan

open BurstRAM BurstRAM.PrivateRAM Compression CompressorRecords DFS LocalHistory NetworkKernel
open TraversalRows
open scoped Fin.CommRing

variable {w p r k a g : ℕ}
  {M : Machine w p r k}
  {reg : Fin 16 ↪ Fin r}
variable {port : Fin (2 ^ a) → Fin k}
variable {ret : Fin p} {m : Memory w} {X : State a g}
variable {T : IncidenceDirectory w} {A : Arena} {older cap : ℕ} {header : Fin 17 → Fin p}

/-- Runtime layout data read from the chosen physical level. -/
def directory (a older cap : ℕ) (A : Arena) (T : IncidenceDirectory w) : ChildHeader.Fields w :=
  ⟨(older : Word w), ((cap + 2 : ℕ) : Word w), ((2 ^ a : ℕ) : Word w), (A.start : Word w),
    (A.stride : Word w), T.actualIn, T.width⟩

end PairSimulation.NodeArguments.ChildScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotCoreAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Access bounds of the five sorted-slot workers on the selected branch

Recover the owner records, zero counters and sorted fields at their actual
phase boundaries. This gives the addresses of every emitted probe, including
the indirect row and inverse-field lookups.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Build

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {a b g w : ℕ} {δ factor : ℝ} {k : Type*} [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)
noncomputable local instance instDecidableEqBase_p2 : DecidableEq X.Base := Classical.decEq _

/-- The two-way rectangular slot order on this actual selected network. -/
noncomputable abbrev OrderedTables (side : Bool) (h : Heads) (mem : Memory w) :=
  let s := levelShape (b := b) X
  let tags := bitWordFinEquiv (packingTagBits (2^a))
  let D := slotDirectory X.packingData s.subdivisions X.baseIndex tags (bitWordFinEquiv g) side (pad := pad s)
  let degree := fun v ↦ (slotDirectory_degree X.packingData s.subdivisions X.baseIndex tags (bitWordFinEquiv g)
    (two_le_packingColors a) side v).trans (Nat.add_sub_of_le ready.degree_budget)
  Tables D (2^b) (rowsHead s h) (inverseHead s h) degree mem

end CompressorRecords.ShrinkSlots.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleAbsolute
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing absolute motif identifiers after the width and AB scans

The old gathered-key rectangle is available after ranking. The final scan
reads the retained classifier keys, owners and ranks, and replaces the two
halves of this rectangle with the thick auxiliary words and dense CD arc IDs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan

open BurstRAM PrimedStackRAM Compression Compression.PackingData BundleKeys BundleWidthScatter
open scoped Classical Fin.CommRing

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w}

/-- The first absolute CD motif-ID address in the second half of the reused gathered-key
rectangle. -/
def absoluteHead (z : ShrinkRankSpace.Shape) (w : ℕ) : Word w := Fin.ofNat _ (z.gathered+z.B*z.Q)

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkOldHalfAddresses
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stored old half-wires at the four shrink demand endpoints

At A and B each demand coordinate uses the old wire and bit selected by
the common bundle ordering. At C and D it uses the original unsplit wire.
The incoming pointer is at the actual target and its incoming slot. All
four reads allow arbitrary independent child half-wire assignments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkOldHalves

open Compression Compression.PackingData LocalHistory NodeArguments BurstRAM DFS
open scoped Fin.CommRing

variable {a g w endAddr : ℕ} (X : State a (packingLaneBits a g))
local notation "P" => X.packingData
local notation "I" => X.packingInputIso


variable (layout : Bool)
local notation "Site" => Compression.Site X.Base (BitWord (packingTagBits (2 ^ a))) (BitWord g)

/-- Scratch contains the child packets for precisely the old sites placed
at the given new site, with the packing isomorphism reversed on their values. -/
def PlacedPackets (A : Arena) (nodes : X.network.Site → ℕ) (priv : Word w → Word w)
    (site : Site) (x : (P).PlacedHalf X.packingWidth layout site) (endAddr : ℕ) : Prop :=
  ∀ u h, let z := (X.packingHalfEquiv u).symm (x u h)
         let q := Packet.mk (nodes ((I).site u)) (packed X _ z)
         q.Fits A w endAddr ∧ q.Stored A (scratch endAddr priv)

end PairSimulation.ShrinkOldHalves

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCallHeader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the selected shrink map header

The physical level contains a term head, a ten-word row stride, the selected
layout and the dense AB/CD pair head. The number of private hidden slots
comes from the actual base and residual lane counts of this level. Reading
the classified CD row and its source-thickness flag supplies the direct
pointers at C and D, including when the independent half-words disagree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCallHeader

open Compression Compression.PackingData Compression.ShrinkMotif CompressorRecords
open BurstRAM BurstRAM.PrivateRAM CompressorRecords.PhaseRecipe
open MotifGrid MotifBlocks MotifConversion
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (sel : X.ShrinkSelection F) (m : X.packingData.Motif)

local notation "P" => X.packingData
local notation "d" => 2 ^ a
local notation "arcs" => BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "arcCount" => Fintype.card X.Base * 2 ^ (packingLaneBits a g) * d
local notation "side" => X.packingData.shrinkTermLayout F X.shrinkNumber X.packingWidth sel

/-- Classical equality on old base vertices for interpreting the selected motif's native field
and bundle pointers. -/
noncomputable local instance instDecidableEqBase_r942a7d_1 : DecidableEq X.Base := Classical.decEq _
variable (pub : Fin 5 → Word w)
  (state level : Word w)
  (mem : Memory w)

variable (A : NodeArguments.Arena) (T : IncidenceDirectory w) (origin older stride bankBase : ℕ)
variable (hidden slotStride hist : ℕ)
local notation "plan" => ShrinkInput.plan X origin
local notation "q" => ShrinkRankSpace.Shape.collectBank plan w
local notation "rank" => ShrinkWidthArena.scatterBank T q
  (CursorRAM.encode w (ShrinkRankSpace.Shape.ranks plan)) (ShrinkInput.widthBase X origin)
local notation "pre" => ShrinkInput.placementBank X T origin
local notation "term" => ShrinkInput.termHead (w := w) X origin
local notation "dense" => ShrinkInput.demandHead (w := w) X origin

/-- The scalar slots and graph-array heads of the actual old level, read as
machine words at their offsets in the published header. -/
structure Level : Prop where
  vertices : mem (level + 0).val = (Fintype.card X.Base : Word w)
  degree : mem (level + 1).val = ((2 ^ a : ℕ) : Word w)
  lanes : mem (level + 2).val = ((2 ^ packingLaneBits a g : ℕ) : Word w)
  residual : mem (level + 3).val = ((2 ^ g : ℕ) : Word w)
  oldLayer : mem (level + 14).val = (older : Word w)
  rowStride : mem (level + 15).val = (stride : Word w)
  termHead : mem (level + 36).val = term
  termStride : mem (level + 37).val = 10
  layout : mem (level + 38).val = ((side).toNat : Word w)
  abBank : mem (level + 43).val = (bankBase : Word w)
  owner : mem (level + 44).val = ((plan).owner : Word w)
  rankHead : mem (level + 45).val = ((plan).ranks : Word w)
  ids : mem (level + 46).val = ((plan).ids : Word w)
  demandHead : mem (level + 47).val = dense
  actualOut : mem (level + 57).val = T.actualOut
  actualIn : mem (level + 58).val = T.actualIn
  width : mem (level + 59).val = T.width

/-- Retained source data from the original port classifier, ranker, and
preliminary placement pass in the memory on which this resident executes. -/
structure OldTables : Prop where
  preimages : PreimagesAt q (BundleLists.wordOwner (P) arcs sites) mem arcCount
  ranked : BundleWidthScatter.RankedInput (P) X.shrinkNumber X.shrinkOrder arcs sites rank mem
    X.packingWidth
  incidence : T.ActualColumns X mem
  thickness : ShrinkRAM.PlacementColumns X.slots X.baseIndex pre false mem

end PairSimulation.ShrinkCallHeader

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native owner columns for hidden and map residents of a shrinking node

The dense CD array comes from the classified old-port scatter. The selected
layout supplies the absolute role rows. A scan over the motif-major order
uses exactly these two inputs to materialize each resident's packed owner.
-/

namespace OAI
namespace Computability
namespace VPVNP

set_option maxHeartbeats 1500000

namespace CompressorRecords.ShrinkResidentDirectory

open Compression Compression.SurvivingSlots BurstRAM BurstRAM.PrivateRAM
open PrimedStackRAM PairSimulation.LocalHistory ShrinkHistoryRows ResidentOwners
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- Motif-major scan order for resident occurrences, with four internal fields or six party
maps per motif according to `maps`. -/
noncomputable abbrev oldOrder (maps : Bool) := (shrinkMotifOrder X).prod (Order.fin (arity maps))

/-- Select the packed role of an internal field or a party map from its local index and the
chosen shrink layout. -/
def role : (maps : Bool) → Bool → Fin (arity maps) → PackedRole
  | false => ShrinkMotif.internalRole
  | true => ShrinkMotif.partyRole

/-- Packed site owning a given motif's field or map occurrence, found from its surviving role
under the selected layout. -/
noncomputable abbrev place (maps layout : Bool) (x : X.packingData.Motif × Fin (arity maps)) :=
  packedSiteEquiv (X.packingData.survivingRole layout (role maps layout x.2) x.1)

end CompressorRecords.ShrinkResidentDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A cursor-controlled burst RAM for the two primed input passes

Each public cursor dispatches one skip, choice-and-write, literal write, or read-and-write.
Private control is re-created at the beginning of each call. The external memory is read
only by a `read` instruction. Cursor `M` is an explicit halt, so the `M` data calls can
also be used as a prefix returning the terminal cursor for the subsequent grammar parse.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {M w : ℕ}

/-- One input-pass action. It skips a position, stores a chosen bit at an address, or copies a
literal or fetched word to its destination. -/
inductive Item (w : ℕ)
  | skip
  | choose (addr : Word w)
  | copy (src : CopySource w) (dest : Word w)

/-- Test whether this schedule item consumes a nondeterministic bit choice. -/
def Item.owns : Item w → Bool
  | .choose _ => true
  | _ => false

/-- The exact choice stream for one item, a singleton for a choice and empty for a skip or
copy. -/
def Item.bits (op : Item w) (b : Bool) : List Bool := if op.owns then [b] else []

/-- Events and successor cursor for the scheduled action on the supplied memory and choice bit. -/
def Item.report (op : Item w) (bitWord : Bool → Word w) (next : Word w) (m : Memory w)
    (b : Bool) : Report w :=
  match op with
  | .skip => ⟨[], some next⟩
  | .choose a => cellReport true a next bitWord b
  | .copy src dst => copyReport src dst next m

/-- External memory after a skip, a write of an encoded choice bit, or a copy from the
indicated source. -/
def Item.memory (op : Item w) (bitWord : Bool → Word w) (m : Memory w) (b : Bool) : Memory w :=
  match op with
  | .skip => m
  | .choose a => writeMemory m a (bitWord b)
  | .copy src dst => writeMemory m dst (CopySource.get m src)

@[simp] theorem Item.report_result (op : Item w) (bitWord : Bool → Word w) (next : Word w)
    (m : Memory w) (b : Bool) : (op.report bitWord next m b).result = some next := by
  cases op <;> rfl

@[simp] theorem Item.after_report (op : Item w) (bitWord : Bool → Word w) (next : Word w)
    (m : Memory w) (b : Bool) : after m (op.report bitWord next m b).events = op.memory bitWord m b := by
  cases op with
  | skip | choose => rfl
  | copy src dst => exact after_copyReport src dst next m

theorem Item.report_probes (op : Item w) (bitWord : Bool → Word w) (next : Word w)
    (m : Memory w) (b : Bool) : (op.report bitWord next m b).probes ≤ 2 := by
  cases op with
  | skip | choose => simp [Item.report, Report.probes, cellReport, countProbes]
  | copy src dst => cases src <;> simp [Item.report, Report.probes, copyReport, countProbes]

/-- Represent a schedule position up to and including the terminal position as a word, using
the bound on the entire schedule. -/
def cursor (fit : M < 2^w) (k : ℕ) (hk : k ≤ M) : Word w := ⟨k, hk.trans_lt fit⟩

/-- Cursor returned after executing the item at index `i`, representing position `i + 1`. -/
def successor (fit : M < 2^w) (i : Fin M) : Word w := cursor fit (i.val+1) i.isLt

/-- Control states of the scheduled input machine for visiting an item, writing its word,
returning the next cursor, halting or rejecting an invalid cursor. -/
inductive Dispatch (w : ℕ)
  | visit (op : Item w) (next : Word w)
  | write (addr value next : Word w)
  | finish (next : Word w)
  | halt
  | invalid

/-- Execute one schedule item per burst call, branch at each bit choice, and halt when the
persistent cursor reaches the item count. -/
def scheduledProgram (ops : Fin M → Item w) (bitWord : Bool → Word w) (fit : M < 2^w) :
    Program w (Dispatch w) where
  start s := if h : s.val < M then .visit (ops ⟨s.val, h⟩) (successor fit ⟨s.val,h⟩)
    else if s.val = M then .halt else .invalid
  step
    | .visit .skip next => .finish (some next)
    | .visit (.choose a) next => .branch (fun b ↦ .write a (bitWord b) next)
    | .visit (.copy (.literal v) dst) next => .write dst v (.finish next)
    | .visit (.copy (.fetch a) dst) next => .read a (fun v ↦ .write dst v next)
    | .write a v next => .write a v (.finish next)
    | .finish next => .finish (some next)
    | .halt => .finish none
    | .invalid => .reject

/-- Terminal schedule report with an empty trace and no successor cursor. -/
def haltReport (w : ℕ) : Report w := ⟨[], none⟩

/-- Reports of a schedule on the designated branch bits, evaluating each fetch against
memory after the preceding call. The final halt is separate. -/
def scheduledReports (ops : Fin M → Item w) (bitWord : Bool → Word w) (fit : M < 2^w)
    (f : Fin M → Bool) : List (Fin M) → Memory w → List (Report w)
  | [], _ => []
  | i :: xs, m => (ops i).report bitWord (successor fit i) m (f i) ::
    scheduledReports ops bitWord fit f xs ((ops i).memory bitWord m (f i))

@[simp] theorem start_item (ops : Fin M → Item w) (bitWord : Bool → Word w) (fit : M < 2^w)
    (i : Fin M) : (scheduledProgram ops bitWord fit).start (cursor fit i.val i.isLt.le) =
      .visit (ops i) (successor fit i) := by simp [scheduledProgram, cursor, i.isLt]

@[simp] theorem start_halt (ops : Fin M → Item w) (bitWord : Bool → Word w) (fit : M < 2^w) :
    (scheduledProgram ops bitWord fit).start (cursor fit M le_rfl) = .halt := by
  simp [scheduledProgram, cursor]

theorem execute_item (ops : Fin M → Item w) (bitWord : Bool → Word w) (fit : M < 2^w)
    (op : Item w) (next : Word w) (m : Memory w) (b : Bool) :
    execute (scheduledProgram ops bitWord fit) 3 (.visit op next) m (op.bits b) =
      some (op.report bitWord next m b) := by
  cases op with
  | skip | choose => rfl
  | copy src dst => cases src <;> rfl

/-- A successful data call consumes one bit precisely at a choice instruction. -/
theorem execute_item_only (ops : Fin M → Item w) (bitWord : Bool → Word w) (fit : M < 2^w)
    (op : Item w) (next : Word w) (m : Memory w) (bs : List Bool) (r : Report w)
    (h : execute (scheduledProgram ops bitWord fit) 3 (.visit op next) m bs = some r) :
    ∃ b, bs = op.bits b ∧ r = op.report bitWord next m b := by
  cases op with
  | skip =>
    cases bs with
    | nil => exact ⟨false, rfl, (Option.some.inj h).symm⟩
    | cons => contradiction
  | choose a =>
    cases bs with
    | nil => contradiction
    | cons b bs => cases bs with
      | nil => exact ⟨b, rfl, (Option.some.inj h).symm⟩
      | cons => contradiction
  | copy src dst =>
    cases bs with
    | nil => cases src <;> exact ⟨false, rfl, (Option.some.inj h).symm⟩
    | cons => cases src <;> contradiction

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete native execution of the cursor-controlled input program

Every accepting native path performs the entire public schedule followed by one
halt call. Its only private branch bits are those at the scheduled choice positions.
Conversely, every such assignment determines all reads, writes and reports uniquely.
The prefix theorem allows replacing the terminal call with the grammar parser.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {M w : ℕ}

/-- Final memory obtained by executing the indicated cursor items. -/
def scheduledMemory (ops : Fin M → Item w) (bitWord : Bool → Word w) (f : Fin M → Bool) :
    List (Fin M) → Memory w → Memory w
  | [], m => m
  | i :: xs, m => scheduledMemory ops bitWord f xs ((ops i).memory bitWord m (f i))

theorem after_scheduledReports (ops : Fin M → Item w) (bitWord : Bool → Word w) (fit : M < 2^w)
    (f : Fin M → Bool) (xs : List (Fin M)) (m : Memory w) :
    after m (eventLog (scheduledReports ops bitWord fit f xs m)) = scheduledMemory ops bitWord f xs m := by
  induction xs generalizing m with
  | nil => rfl
  | cons i xs ih =>
    simp only [scheduledReports, eventLog, List.flatMap_cons, scheduledMemory]
    rw [show ∀ es tail, after m (es ++ tail) = after (after m es) tail by simp [after]]
    rw [Item.after_report]
    exact ih _

theorem run_prefix_aux {C : Type*} (P : Program w C) (fuel : ℕ) (ops : Fin M → Item w)
    (bitWord : Bool → Word w) (fit : M < 2^w)
    (hstep : ∀ (i : Fin M) (m : Memory w) (b : Bool),
      execute P fuel (P.start (cursor fit i.val i.isLt.le)) m ((ops i).bits b) =
        some ((ops i).report bitWord (successor fit i) m b)) (f : Fin M → Bool) (cells : List (Fin M)) (k : ℕ) (hk : k ≤ M) (ha : Aligned k cells)
    (m : Memory w) (tail : List (List Bool)) :
    runSegment P fuel (some (cursor fit k hk)) m
      (cells.map (fun i ↦ (ops i).bits (f i)) ++ tail) =
      (runSegment P fuel (some (cursor fit M le_rfl))
        (scheduledMemory ops bitWord f cells m) tail).map
        (fun ts ↦ scheduledReports ops bitWord fit f cells m ++ ts) := by
  induction cells generalizing k m with
  | nil =>
    have he : k = M := by simpa using ha.2
    subst k
    simp [scheduledReports, scheduledMemory]
  | cons i xs ih =>
    obtain ⟨hi, ht⟩ := aligned_cons ha
    subst k
    simp only [List.map_cons, List.cons_append, runSegment, hstep,
      Item.after_report, Item.report_result, scheduledReports, scheduledMemory]
    rw [show successor fit i = cursor fit (i.val+1) i.isLt by rfl, ih _ _ ht]
    simp only [Option.map_map, Function.comp_def]

/-- Stitch this input stage to any following program with the same data calls. At cursor
`M` its continuation can start the grammar parser; the prefix fixes its memory and leaves
its private choice streams untouched. -/
theorem splice_scheduledPrefix {C : Type*} (P : Program w C) (fuel : ℕ) (ops : Fin M → Item w)
    (bitWord : Bool → Word w) (fit : M < 2^w)
    (hstep : ∀ (i : Fin M) (m : Memory w) (b : Bool),
      execute P fuel (P.start (cursor fit i.val i.isLt.le)) m ((ops i).bits b) =
        some ((ops i).report bitWord (successor fit i) m b))
    (f : Fin M → Bool) (m : Memory w) (tail : List (List Bool)) :
    runSegment P fuel (some 0) m ((List.finRange M).map (fun i ↦ (ops i).bits (f i)) ++ tail) =
      (runSegment P fuel (some (cursor fit M le_rfl)) (scheduledMemory ops bitWord f (List.finRange M) m)
        tail).map (fun ts ↦ scheduledReports ops bitWord fit f (List.finRange M) m ++ ts) :=
  run_prefix_aux P fuel ops bitWord fit hstep f _ 0 (Nat.zero_le _) (aligned_all M) m tail

/-- Execute the data calls and supply an arbitrary continuation from the terminal cursor. -/
theorem scheduled_prefix (ops : Fin M → Item w) (bitWord : Bool → Word w) (fit : M < 2^w)
    (f : Fin M → Bool) (m : Memory w) (tail : List (List Bool)) :
    runSegment (scheduledProgram ops bitWord fit) 3 (some 0) m
      ((List.finRange M).map (fun i ↦ (ops i).bits (f i)) ++ tail) =
      (runSegment (scheduledProgram ops bitWord fit) 3 (some (cursor fit M le_rfl))
        (scheduledMemory ops bitWord f (List.finRange M) m) tail).map
        (fun ts ↦ scheduledReports ops bitWord fit f (List.finRange M) m ++ ts) :=
  splice_scheduledPrefix _ _ _ _ _ (fun i mem b ↦ by
    rw [start_item]
    exact execute_item ops bitWord fit (ops i) (successor fit i) mem b) f m tail

/-- Every scheduled assignment yields its complete native report list. -/
theorem run_generated (ops : Fin M → Item w) (bitWord : Bool → Word w) (fit : M < 2^w)
    (f : Fin M → Bool) (m : Memory w) :
    runSegment (scheduledProgram ops bitWord fit) 3 (some 0) m
      ((List.finRange M).map (fun i ↦ (ops i).bits (f i)) ++ [[]]) =
      some (scheduledReports ops bitWord fit f (List.finRange M) m ++ [haltReport w]) := by
  rw [scheduled_prefix, runSegment, start_halt]
  rfl

theorem unpack_call {C : Type*} (P : Program w C) (fuel : ℕ) (s : Word w) (m : Memory w)
    (bs : List Bool) (more : List (List Bool)) (rs : List (Report w))
    (h : runSegment P fuel (some s) m (bs::more) = some rs) :
    ∃ r ts, execute P fuel (P.start s) m bs = some r ∧
      runSegment P fuel r.result (after m r.events) more = some ts ∧ rs = r::ts := by
  rw [runSegment] at h
  cases he : execute P fuel (P.start s) m bs with
  | none => simp [he] at h
  | some r =>
    simp only [he, Option.map_eq_some_iff] at h
    obtain ⟨ts, hr, heq⟩ := h
    exact ⟨r, ts, rfl, hr, heq.symm⟩

theorem generated_of_run (ops : Fin M → Item w) (bitWord : Bool → Word w) (fit : M < 2^w)
    (cells : List (Fin M)) (k : ℕ) (hk : k ≤ M) (ha : Aligned k cells)
    (m : Memory w) (bits : List (List Bool)) (rs : List (Report w))
    (hr : runSegment (scheduledProgram ops bitWord fit) 3 (some (cursor fit k hk)) m bits = some rs)
    (hend : endState (some (cursor fit k hk)) rs = none) :
    ∃ f : Fin M → Bool, bits = cells.map (fun i ↦ (ops i).bits (f i)) ++ [[]] := by
  induction cells generalizing k m bits rs with
  | nil =>
    have he : k = M := by simpa using ha.2
    subst k
    cases bits with
    | nil => simp [runSegment] at hr; subst rs; contradiction
    | cons bs more =>
      obtain ⟨r, ts, he, ht, rfl⟩ := unpack_call _ 3 _ _ _ _ _ hr
      rw [start_halt] at he
      cases bs with
      | nil =>
        have heq : haltReport w = r := Option.some.inj he
        subst r
        cases more with
        | nil => exact ⟨fun _ ↦ false, rfl⟩
        | cons => contradiction
      | cons => contradiction
  | cons i xs ih =>
    obtain ⟨hi, ht⟩ := aligned_cons ha
    have fresh := aligned_fresh ha
    subst k
    cases bits with
    | nil => simp [runSegment] at hr; subst rs; contradiction
    | cons bs more =>
      obtain ⟨r, ts, he, hr', rfl⟩ := unpack_call _ 3 _ _ _ _ _ hr
      rw [start_item] at he
      obtain ⟨b, rfl, rfl⟩ := execute_item_only _ _ _ _ _ _ _ _ he
      simp only [Item.after_report, Item.report_result] at hr'
      simp only [endState, Item.report_result] at hend
      obtain ⟨f, rfl⟩ := ih _ i.isLt ht _ _ ts hr' hend
      refine ⟨fun j ↦ if j = i then b else f j, ?_⟩
      simp only [List.map_cons, List.cons_append, ↓reduceIte, List.cons.injEq, true_and]
      congr 1
      apply List.map_congr_left
      intro j hj
      have hne : j ≠ i := fun h ↦ fresh (h ▸ hj)
      simp [hne]

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMRunEquiv
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choice histories of the scheduled primed-input RAM

A native RAM path records one list of branch choices per call. A choose item
contributes a singleton and every other item contributes the empty list, as
does the final accepting call. Reading the singleton at each owner recovers
the chosen assignment even when several branches write equal words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {M w : ℕ}

/-- The external probes of each scheduled item, fixed independently of the bits
and the words fetched from memory. -/
def Item.probeCount : Item w → ℕ
  | .skip => 0
  | .choose _ | .copy (.literal _) _ => 1
  | .copy (.fetch _) _ => 2

@[simp] theorem Item.probes_eq_probeCount (op : Item w) (bitWord : Bool → Word w)
    (next : Word w) (m : Memory w) (b : Bool) :
    (op.report bitWord next m b).probes = op.probeCount := by
  cases op with
  | skip | choose => rfl
  | copy src dst => cases src <;> rfl

/-- Cost of the data calls and the final one-unit halt. -/
def scheduledCost (ops : Fin M → Item w) : ℕ :=
  ((List.finRange M).map (fun i ↦ 1 + (ops i).probeCount)).sum + 1

theorem scheduledReports_cost (ops : Fin M → Item w) (bitWord : Bool → Word w)
    (fit : M < 2^w) (g : Fin M → Bool) (cells : List (Fin M)) (m : Memory w) :
    RAMBuckets.cost Report.probes (scheduledReports ops bitWord fit g cells m) =
      (cells.map (fun i ↦ 1 + (ops i).probeCount)).sum := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih => simp [scheduledReports, RAMBuckets.cost, ih]

theorem generated_cost (ops : Fin M → Item w) (bitWord : Bool → Word w)
    (fit : M < 2^w) (g : Fin M → Bool) (m : Memory w) :
    RAMBuckets.cost Report.probes (scheduledReports ops bitWord fit g (List.finRange M) m ++
      [haltReport w]) = scheduledCost ops := by
  rw [RAMBuckets.cost_append, scheduledReports_cost]
  rfl

theorem scheduledReports_probes (ops : Fin M → Item w) (bitWord : Bool → Word w)
    (fit : M < 2^w) (g : Fin M → Bool) (cells : List (Fin M)) (m : Memory w) :
    ∀ r ∈ scheduledReports ops bitWord fit g cells m, r.probes ≤ 2 := by
  induction cells generalizing m with
  | nil => simp [scheduledReports]
  | cons i cells ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | ht
    · exact Item.report_probes ..
    · exact ih _ _ ht

/-- Both caps used by the parsimonious transcript construction hold whenever
the public cost fits the global budget and each site permits three units. -/
theorem scheduledReports_withinCaps (ops : Fin M → Item w) (bitWord : Bool → Word w)
    (fit : M < 2^w) (g : Fin M → Bool) (m : Memory w) {S H : ℕ}
    (hH : 3 ≤ H) (hTotal : scheduledCost ops ≤ S * H) :
    withinCaps S H (scheduledReports ops bitWord fit g (List.finRange M) m ++ [haltReport w]) := by
  constructor
  · rwa [generated_cost]
  · intro r hr
    rcases List.mem_append.mp hr with h | h
    · have := scheduledReports_probes ops bitWord fit g _ m r h
      omega
    · obtain rfl := List.mem_singleton.mp h
      change 1 + 0 ≤ H
      omega

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMOpcodePaths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native path correspondence for the physical primed input passes

Each data call reads three supplied cut lengths before performing its scheduled item.
The physical machine may take extra private steps. Across the entire input stage its
branch choices, returned cursors and final memory agree with the schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {w M : ℕ} {C : Type*}

/-- A successful call consumes its entire choice stream. Appending an unused
nonempty suffix to that same stream therefore rejects. -/
theorem execute_extra_choices {P : Program w C} {fuel : ℕ} {c : C} {m : Memory w}
    {bs : List Bool} {r : Report w} (hr : execute P fuel c m bs = some r)
    (extra : List Bool) (hne : extra ≠ []) : execute P fuel c m (bs ++ extra) = none := by
  induction fuel generalizing c m bs r with
  | zero => simp [execute] at hr
  | succ fuel ih =>
    cases hc : P.step c with
    | reject => simp [execute, hc] at hr
    | finish v =>
      cases bs with
      | nil => simp [execute, hc, hne]
      | cons => simp [execute, hc] at hr
    | branch next =>
      cases bs with
      | nil => simp [execute, hc] at hr
      | cons b tail =>
        obtain ⟨_, he, _⟩ := Option.map_eq_some_iff.mp (by simpa only [execute, hc] using hr)
        simp only [List.cons_append, execute, hc, ih he, Option.map_none]
    | localStep next | read _ next | write _ _ next =>
      obtain ⟨_, he, _⟩ := Option.map_eq_some_iff.mp (by simpa only [execute, hc] using hr)
      simp only [execute, hc, ih he, Option.map_none]

theorem only_item_choices {P : Program w C} {fuel : ℕ} {c : C} {m : Memory w}
    (op : Item w) (report : Bool → Report w)
    (ok : ∀ b, execute P fuel c m (op.bits b) = some (report b))
    {bs : List Bool} {r : Report w} (hr : execute P fuel c m bs = some r) :
    ∃ b, bs = op.bits b := by
  cases h : op.owns with
  | false =>
    have he : execute P fuel c m [] = some (report false) := by simpa [Item.bits,h] using ok false
    by_cases hn : bs = []
    · exact ⟨false, by simp [Item.bits,h,hn]⟩
    · have := execute_extra_choices he bs hn
      simp [hr] at this
  | true =>
    have he (b : Bool) : execute P fuel c m [b] = some (report b) := by simpa [Item.bits,h] using ok b
    cases bs with
    | nil =>
      have := execute_extra_choices hr [false] (by simp)
      simp [he] at this
    | cons b bs =>
      by_cases hn : bs = []
      · exact ⟨b, by simp [Item.bits,h,hn]⟩
      · have ha := execute_extra_choices (he b) bs hn
        simp [hr] at ha

theorem invalid_choices {P : Program w C} {fuel : ℕ} {c : C} {m : Memory w}
    (op : Item w) (report : Bool → Report w)
    (ok : ∀ b, execute P fuel c m (op.bits b) = some (report b))
    {bs : List Bool} (bad : ¬ ∃ b, bs = op.bits b) : execute P fuel c m bs = none := by
  cases hx : execute P fuel c m bs with
  | none => rfl
  | some r => exact False.elim (bad (only_item_choices _ report ok hx))

/-- Local contract of the physical input-stage machine. Only prescribed input
streams need to be checked; exact use of bits rules out any other path. -/
structure PhysicalSchedule (P : Program w C) (fuel : ℕ) (ops : Fin M → Item w)
    (bitWord : Bool → Word w) (fit : M < 2^w) (Pre : Memory w → Prop) where
  /-- Native report for one scheduled data call at the given incoming memory and choice bit. -/
  report : Fin M → Memory w → Bool → Report w
  /-- Native report for the halt call at the cursor just beyond the final data item. -/
  last : Memory w → Report w
  data : ∀ i m b, Pre m → execute P fuel (P.start (cursor fit i.val i.isLt.le)) m ((ops i).bits b) =
    some (report i m b)
  result : ∀ i m b, Pre m → (report i m b).result = some (successor fit i)
  memory : ∀ i m b, Pre m → after m (report i m b).events = (ops i).memory bitWord m b
  probes : ∀ i m b, Pre m → (report i m b).probes = (ops i).probeCount + 3
  closed : ∀ i m b, Pre m → Pre ((ops i).memory bitWord m b)
  halt : ∀ m, Pre m → execute P fuel (P.start (cursor fit M le_rfl)) m [] = some (last m)
  halt_result : ∀ m, Pre m → (last m).result = none
  halt_memory : ∀ m, Pre m → after m (last m).events = m
  halt_probes : ∀ m, Pre m → (last m).probes = 0

/-- Agreement of two native histories, including their extra cut-length probes.
A returning data call incurs three extra probes; the terminal call incurs none. -/
inductive MatchedReports : Memory w → List (Report w) → List (Report w) → Prop
  | nil (m) : MatchedReports m [] []
  | cons {m a b xs ys}
      (result : a.result = b.result) (memory : after m a.events = after m b.events)
      (probes : a.probes = b.probes + (if b.result.isSome then 3 else 0))
      (tail : MatchedReports (after m b.events) xs ys) : MatchedReports m (a :: xs) (b :: ys)

namespace MatchedReports

theorem endState_eq {m : Memory w} {xs ys : List (Report w)} (h : MatchedReports m xs ys)
    (s : Option (Word w)) : endState s xs = endState s ys := by
  induction h generalizing s with
  | nil => rfl
  | cons he _ _ _ ih => simp only [endState, he, ih]

theorem after_eq {m : Memory w} {xs ys : List (Report w)} (h : MatchedReports m xs ys) :
    after m (eventLog xs) = after m (eventLog ys) := by
  induction h with
  | nil => rfl
  | cons _ hm _ _ ih =>
    simp only [eventLog, List.flatMap_cons, after, List.foldl_append] at hm ih ⊢
    rw [hm, ih]

theorem cost_eq {m : Memory w} {xs ys : List (Report w)} (h : MatchedReports m xs ys) :
    RAMBuckets.cost Report.probes xs = RAMBuckets.cost Report.probes ys +
      3 * (ys.filter fun r ↦ r.result.isSome).length := by
  induction h with
  | nil => rfl
  | @cons m a b xs ys _ _ hp _ ih =>
    cases he : b.result <;> simp [he, RAMBuckets.cost] at hp ⊢ <;> omega

theorem per_call {m : Memory w} {xs ys : List (Report w)} (h : MatchedReports m xs ys)
    (hy : ∀ b ∈ ys, 1 + b.probes ≤ 3) : ∀ a ∈ xs, 1 + a.probes ≤ 6 := by
  induction h with
  | nil => simp
  | @cons m a b xs ys _ _ hp _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · have h₀ := hy b (List.mem_cons_self ..)
      split at hp <;> omega
    · exact ih (fun t ht ↦ hy t (List.mem_cons_of_mem _ ht)) z hz

theorem prepend {m : Memory w} {a b : Report w} {xs ys : Option (List (Report w))}
    (hr : a.result = b.result) (hm : after m a.events = after m b.events)
    (hp : a.probes = b.probes + (if b.result.isSome then 3 else 0))
    (h : Option.Rel (MatchedReports (after m b.events)) xs ys) :
    Option.Rel (MatchedReports m) (xs.map (a :: ·)) (ys.map (b :: ·)) := by
  cases h with
  | none => exact .none
  | some ht => exact .some (.cons hr hm hp ht)

end MatchedReports

namespace PhysicalSchedule

variable {P : Program w C} {fuel : ℕ} {ops : Fin M → Item w} {bitWord : Bool → Word w}
  {fit : M < 2^w} {Pre : Memory w → Prop}
variable (R : PhysicalSchedule P fuel ops bitWord fit Pre)

include R

/-- Run the physical and scheduled interpreters on the same sequence of streams.
They reject together, or return matching histories, from any valid cursor. -/
theorem run_matched (k : ℕ) (hk : k ≤ M) (m : Memory w) (hm : Pre m) (bs : List (List Bool)) :
    Option.Rel (MatchedReports m)
      (runSegment P fuel (some (cursor fit k hk)) m bs)
      (runSegment (scheduledProgram ops bitWord fit) 3 (some (cursor fit k hk)) m bs) := by
  induction bs generalizing k m with
  | nil => exact .some (.nil m)
  | cons bits more ih =>
    by_cases hi : k < M
    · let i : Fin M := ⟨k,hi⟩
      have hd (b : Bool) : execute P fuel (P.start (cursor fit k hk)) m ((ops i).bits b) =
          some (R.report i m b) := R.data i m b hm
      have hg (b : Bool) :
          execute (scheduledProgram ops bitWord fit) 3
            ((scheduledProgram ops bitWord fit).start (cursor fit k hk)) m ((ops i).bits b) =
          some ((ops i).report bitWord (successor fit i) m b) := by
        rw [show cursor fit k hk = cursor fit i.val i.isLt.le by rfl, start_item, execute_item]
      by_cases good : ∃ b, bits = (ops i).bits b
      · obtain ⟨b,rfl⟩ := good
        have step := R.memory i m b hm
        have next := R.result i m b hm
        have count := R.probes i m b hm
        simp only [runSegment, hd, hg, next, step, Item.report_result, Item.after_report]
        apply MatchedReports.prepend (next.trans (Item.report_result ..).symm)
          (step.trans (Item.after_report ..).symm) (by simp [count])
        rw [Item.after_report, show successor fit i = cursor fit (k+1) hi by rfl]
        exact ih (k+1) hi _ (R.closed i m b hm)
      · simp only [runSegment, invalid_choices _ _ hd good, invalid_choices _ _ hg good,
          Option.rel_none_none]
    · have he : k = M := by omega
      subst k
      have hp := R.halt m hm
      have gen : execute (scheduledProgram ops bitWord fit) 3
          ((scheduledProgram ops bitWord fit).start (cursor fit M le_rfl)) m [] = some (haltReport w) := by
        rw [start_halt]
        rfl
      cases bits with
      | nil =>
        cases more with
        | nil =>
          simp only [runSegment, hp, gen, Option.map_some, Option.rel_some_some]
          exact .cons (R.halt_result m hm) (R.halt_memory m hm) (R.halt_probes m hm) (.nil _)
        | cons =>
          simp only [runSegment, hp, gen, R.halt_result m hm, haltReport, Option.map_none,
            Option.rel_none_none]
      | cons b tail =>
        have hp' := execute_extra_choices hp (b::tail) (by simp)
        have hg' := execute_extra_choices gen (b::tail) (by simp)
        simp only [List.nil_append] at hp' hg'
        simp only [runSegment, hp', hg', Option.rel_none_none]

/-- Physical acceptance and schedule acceptance coincide before imposing budgets. -/
theorem accepts_iff (m : Memory w) (hm : Pre m) (bits : List (List Bool)) :
    (∃ rs, runSegment P fuel (some 0) m bits = some rs ∧ endState (some 0) rs = none) ↔
    ∃ rs, runSegment (scheduledProgram ops bitWord fit) 3 (some 0) m bits = some rs ∧
      endState (some 0) rs = none := by
  have hs := R.run_matched 0 (Nat.zero_le _) m hm bits
  change Option.Rel _ (runSegment P fuel (some 0) m bits)
    (runSegment (scheduledProgram ops bitWord fit) 3 (some 0) m bits) at hs
  cases hP : runSegment P fuel (some 0) m bits <;>
    cases hQ : runSegment (scheduledProgram ops bitWord fit) 3 (some 0) m bits <;>
    simp only [hP, hQ, Option.rel_some_some, Option.not_rel_some_none, Option.not_rel_none_some,
      Option.rel_none_none] at hs <;> try contradiction
  · simp
  · simp [hs.endState_eq (some 0)]

omit R in
theorem returning_count (g : Fin M → Bool) (cells : List (Fin M)) (m : Memory w) :
    ((scheduledReports ops bitWord fit g cells m).filter fun r ↦ r.result.isSome).length =
      cells.length := by
  induction cells generalizing m with
  | nil => rfl
  | cons i xs ih => simp [scheduledReports, ih]

end PhysicalSchedule
end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeProcessorPublic
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Public registers of the fixed site processor

The fields produced by the physical reader share a bank with the cost endpoints
and three instruction tallies. All routines use four temporary stacks in common.
Their finite tables depend only on the processor's fixed parameters.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ProcessorPublic

open BurstRAM ProcessorInput RAMLayout TapeWord

def costed (base : Stacks SiteSetup.Port) (n d e w u : ℕ) (v : Word d) (h : d+e<w) :
    Stacks Port :=
  Function.update (Function.update (capped base n d e w u h) startPort
    (BurstRAM.wordBits (SiteEndpoints.startWord e w v h))) endPort
    (BurstRAM.wordBits (SiteEndpoints.endWord e w v h))

/-- Public bank after fuel, credits, choice budget, global cap, site endpoints, and the fixed
initial word have been prepared. -/
def result (base : Stacks SiteSetup.Port) (n d e w u lit : ℕ) (v : Word d) (h : d+e<w) : Stacks Port :=
  Function.update (costed base n d e w u v h) initPort (BurstRAM.wordBits (Fin.ofNat (2^w) lit))

end RAMTape.ProcessorPublic

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSiteRecordWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the address and header words for the initial memory record

Allocate `w` zero bits, trim as many cells as the source width, and prepend the low-order
source bits. For the site address the trim count comes from its public tally. For the
header a scan counts its four actual cells. Every source and scratch stack is restored.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteRecordWords

open BurstRAM TapeWord Function

/-- The same unsigned site address, represented with `w` bits. -/
def addressWord {d w : ℕ} (hd : d ≤ w) (v : Word d) : Word w :=
  ⟨v.val, v.isLt.trans_le (Nat.pow_le_pow_right (by decide) hd)⟩

end RAMTape.SiteRecordWords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeProcessorStartup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the live processor's public bank and initial-record words

Starting with only the raw site input, the program parses its literal prefix and fields,
computes the public bounds and the two cost endpoints, and zero-extends the parsed address
and four header bits into the two words used by the initial memory record.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ProcessorPublic

open BurstRAM ProcessorInput RAMLayout

/-- The two record words occupy their dedicated stacks in the prepared bank. -/
def recordResult (base : Stacks SiteSetup.Port) (n d e w u lit : ℕ) (v : Word d) (hdr : Header)
    (hcap : d+e<w) (hw : 4≤w) : Stacks Port :=
  Function.update (Function.update (result base n d e w u lit v hcap) addressWordPort
    (BurstRAM.wordBits (SiteRecordWords.addressWord (by omega : d ≤ w) v))) headerWordPort
    (BurstRAM.wordBits (headerWord hw hdr))

section Projections

variable (base : Stacks SiteSetup.Port) (n d e w u lit : ℕ) (v : Word d) (hdr : Header)
  (hcap : d+e<w) (hw : 4≤w)

/-- Every parsed input and tally in the setup bank survives the record preparation. -/
@[simp] theorem recordResult_site (i : SiteSetup.Port) :
    recordResult base n d e w u lit v hdr hcap hw (.inl i) = base i := rfl

/-- All public output registers, including the empty shared scratch bank. -/
@[simp] theorem recordResult_extra (i : Extra) :
    recordResult base n d e w u lit v hdr hcap hw (.inr i) =
      match i with
      | .fuel => List.replicate (n^u) true
      | .callCredit => List.replicate (2 * 2^e - 1) true
      | .choiceBudget => List.replicate (2 * 2^e * (n^u+w)) true
      | .bucketLog => List.replicate e true
      | .globalCap => BurstRAM.wordBits (SuccessorParameters.capWord d e w hcap)
      | .startCost => BurstRAM.wordBits (SiteEndpoints.startWord e w v hcap)
      | .endCost => BurstRAM.wordBits (SiteEndpoints.endWord e w v hcap)
      | .initial => BurstRAM.wordBits (Fin.ofNat (2^w) lit)
      | .addressWord => BurstRAM.wordBits (SiteRecordWords.addressWord (by omega : d≤w) v)
      | .headerWord => BurstRAM.wordBits (headerWord hw hdr)
      | .scratch _ => [] := by cases i <;> rfl

end Projections

end RAMTape.ProcessorPublic

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePublicGeometryPorts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading parsed public geometry into the arithmetic interpreter

The physical parser supplies the four unary parameters and its zero-bit
template. The converter writes the four public operands of the ISA bank,
copies the template into its persistent word, and initializes its padded
register words and empty private log. The existing processor stacks are
available throughout the expression evaluation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.PublicGeometry.Physical

open BurstRAM LiveProgram PublicExprMachine

noncomputable instance instFintypePort (r : ℕ) : Fintype (Port r) := by
  letI : Fintype ProcessorPublic.Port := inferInstance
  infer_instance

end RAMTape.PublicGeometry.Physical

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCallABI
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register operands of a selected shrinking map

The locator keeps the old header and the popped node. After the hidden pass
the shared registers also hold the geometry pointer, histogram and the start
of the scratch beyond the leaf verifier stacks. The resident scan supplies
the selected motif ordinal. All descriptor expressions use these six live
words and the external level metadata.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCallABI

open BurstRAM BurstRAM.PrivateRAM CompressorRecords CompressorRecords.PhaseRecipe
open Compression Compression.ShrinkMotif MotifConversion
open scoped Fin.CommRing

variable {w p r : ℕ} (c : Config w p r) (common : Fin 24 ↪ Fin r)


variable {a g : ℕ} (X : State a (packingLaneBits a g)) (m : X.packingData.Motif)
  (degree n rowEnd labels : ℕ) (level : Word w) (mem : Memory w)

/-- First private address after all stacks of capacity `n^40`. -/
noncomputable def hiddenBase (regions : LeafArena.Regions) (n : ℕ) : ℕ :=
  regions.stackBase + Fintype.card LeafStartup.ScalarPort * n ^ 40

end PairSimulation.ShrinkCallABI

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FactorizedCompression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factorized evaluation of a branch of the iterated wire compressor

Commit to the motif indices and the final shared bit strings first. At that
point each surviving position evaluates only the factors in its own placement
fiber. This order of summation is used by the characteristic-zero counter.
-/

namespace OAI.Computability.MultitapeWeakETH.FactorizedCompression

open VPVNP VPVNP.Compression VPVNP.NetworkKernel Finset
open scoped BigOperators Classical
noncomputable section

variable {R : Type*} [CommSemiring R]

/-- Follow the complete original factors along a selected chain of placements. -/
def destination {N Y : _root_.OAI.Computability.VPVNP.NetworkKernel.Network} : TermChain R N Y → N.Site → Y.Site
  | .done _ => id
  | .more t _ tail => destination tail ∘ t.place

/-- Perform each local sum before multiplying across surviving positions. -/
def evaluate {N Y : _root_.OAI.Computability.VPVNP.NetworkKernel.Network} : TermChain R N Y → Factors R N → Factors R Y
  | .done _ => id
  | .more t _ tail => fun F => evaluate tail (t.push F)

/-- The finite outer sum ranges over the admitted motif choices alone. -/
@[instance_reducible] def choiceFintype {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X) : Fintype E.Choices :=
  match E with
  | .done _ => inferInstanceAs (Fintype Unit)
  | .more p tail =>
    letI (i : p.step.Choice) := choiceFintype (tail i)
    inferInstanceAs (Fintype ((i : p.step.Choice) × (tail i).Choices))

local instance instFintypeChoices {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X) :
    Fintype E.Choices := choiceFintype E

end
end OAI.Computability.MultitapeWeakETH.FactorizedCompression
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FormulaExpansion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A finite shared-wire expansion for the exact model count

Outer indices are compression histories and assignments of their surviving
wires. The local expansions remain inside the product. Each leaf factor is
a Boolean test, so a successful leaf consumes no private bits.
-/

namespace OAI.Computability.MultitapeWeakETH.FactorizedCompression

open Algorithms.SubexponentialSAT VPVNP Compression NetworkKernel PairSimulation.LocalHistory
  CompressorRecords Finset
open scoped Classical
noncomputable section

variable {R : Type} [Field R] {I : Type} [Fintype I] (f : I → R)

def optionalReader (p : Prop) [Decidable p] : ChoiceReader {_u : Unit // p} where
  encode _ := []
  read bits := if h : p then some (⟨(),h⟩,bits) else none
  read_iff bits i tail := by
    have h := i.property
    simp [h]

/-- Zero or one monomial, with coefficient one and no template factors. -/
def indicatorParsers {N : _root_.OAI.Computability.VPVNP.NetworkKernel.Network} (A : Factors R N) (binary : ∀ u b, A u b = 0 ∨ A u b = 1) :
    SiteParsers f N where
  factors := A
  witnesses u b := (MonomialWitness.paths f {_z : Unit // A u b = 1}).changeValue (by
    rcases binary u b with h | h <;> simp [h,Fintype.card_subtype])
  read u b := optionalReader (A u b = 1)

end
end OAI.Computability.MultitapeWeakETH.FactorizedCompression
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DyadicBudget
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The savings on a dyadic grid of input volumes

For grid index s, put u = Ks, allocate 3u lane bits and u site-offset bits,
and perform s blocks. Increasing s by one changes the capacity by only the
fixed factor 2^(4K). Along the grid the local sum, selector and shared-wire
bounds all save at least s bits in the volume exponent, up to polynomials.
-/

namespace OAI.Computability.MultitapeWeakETH.DyadicBudget

open VPVNP Compression NetworkKernel PairSimulation.LocalHistory
open scoped Classical
noncomputable section

variable {k R : Type} [Field k] [Field R] {S : BlockSchedule k} (B : S.Templates)

def stepSize := max 1 (max S.laneBits (Nat.clog 2 B.growthConstant))

theorem step_pos : 1 ≤ stepSize B := le_max_left ..

theorem lanes_fit (s : ℕ) : s*S.laneBits ≤ 3*(stepSize B*s) := by
  have h : S.laneBits ≤ stepSize B := (le_max_left ..).trans (le_max_right ..)
  have := Nat.mul_le_mul_right s h
  rw [Nat.mul_comm s]; omega

theorem growth (s : ℕ) : B.growthConstant^s ≤ 2^(stepSize B*s) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  apply (Nat.clog_le_iff_le_pow (by decide)).mp
  exact (le_max_right ..).trans (le_max_right ..)


end
end OAI.Computability.MultitapeWeakETH.DyadicBudget
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_GridProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the full Beneš table from the volume and the formula -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication IntegerMultiplication.Code
open IntegerMultiplication.Staff IntegerMultiplication.Strip IntegerMultiplication.Carry
open NearSquareRoot NearSquareRoot.Benes FormulaRanks DyadicBudget
open scoped Classical
noncomputable section

abbrev regime : Regime Tally := ⟨size,send,Dom.base _⟩

theorem volume_read : Realizes regime List.length := by
  change Poly (fun x : Tally => tally x.length)
  simp only [recover_tally]
  exact Code.Poly.identity

/-- Computing the base-2^b ceiling logarithm requires only ordinary binary
logarithm and division by the fixed block size. -/
theorem index_program (b : ℕ) : Realizes regime (fun x => index b x.length) := by
  let L := (Figure.of_spoken volume_read).short_log
  let A := L.plus (Realizes.fix (b-1))
  have q := (Figure.of_spoken A).quotients (Figure.natural b)
  simp only [index,Nat.clog_pow_left]
  exact q.pay ((diameter _ A).mono fun x => Nat.div_le_self _ _)

abbrev VolumeInput := Tally × Input

def prepare (b : ℕ) (q : VolumeInput) : RawTable :=
  let k := siteWidth b q.1
  filledTable (rows (k,q.2),allFields (widthWithPorts k,capHint b q.1))

attribute [local irreducible] rows filledTable allFields capHint siteWidth widthWithPorts

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPrefixLevelScale
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform size bounds along partial descriptor runs

The next graph is determined by the current selected term. Its width bound
holds as soon as that term has been chosen, even when a later selector has
no admissible terms. The remaining calendar length pays for the growth of
the field widths at every such boundary.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PrefixLevelScale

open Compression CursorBounds CursorNetwork Filter

variable {R : Type*} [CommRing R] {a g b l : ℕ} {X : State a g}

/-- Bounds on the current state and on every branch reached after one more
selection. The terminal graph is included. -/
def Within (positions width : ℕ) : {a g : ℕ} → {X : State a g} →
    StateExecution R b l X → Prop
  | _, _, X, .done _ => X.positions ≤ positions ∧ X.maxWireWidth ≤ width
  | _, _, X, .more _ next => X.positions ≤ positions ∧ X.maxWireWidth ≤ width ∧
      ∀ i, Within positions width (next i)

end CompressorRecords.PrefixLevelScale

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_NativeScale
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical descriptor passes for the formula graph at the sparse volume scale -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords CursorBounds DyadicBudget Filter
open scoped Classical
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

/-- The descriptor theorem's RAM length is a polynomial in the sparse
volume. Its pass calendar has exactly the required number of blocks. -/
def scale (s : ℕ) := 2^(16*(stepSize B*s))

theorem scale_polynomial {N : ℕ} (hN : 1 < N) :
    scale B (index (4*stepSize B) N) ≤ (2^(4*stepSize B)*N)^4 := by
  have h := (grid_cover (b:=4*stepSize B) (by have := step_pos B; omega) hN).2
  apply le_trans _ (Nat.pow_le_pow_left h 4)
  rw [← pow_mul,scale]
  apply Nat.pow_le_pow_right (by decide)
  exact le_of_eq (by ring)

def source (s : ℕ) := CNFNetwork.inputState (S.degreeExponent 0) (3*(stepSize B*s)) (stepSize B*s)

theorem source_shape (s : ℕ) :
    let u := stepSize B*s
    (source B s).positions = (8*u+4)*2^(3*u) ∧ (source B s).maxWireWidth ≤ 2^(u+2) := by
  intro u
  unfold source CNFNetwork.inputState
  rw [PackedSwitches.positions]
  refine ⟨?_,PackedSwitches.width_bound ..⟩
  congr 1
  change 2*(3*u+(u+2))-2+2 = 8*u+4
  omega

theorem source_positions {s : ℕ} (hs : 1 ≤ s) : (source B s).positions ≤ scale B s := by
  let u := stepSize B*s
  have pos : 1 ≤ u := Nat.mul_pos (step_pos B) hs
  rw [(source_shape B s).1]
  change (8*u+4)*2^(3*u) ≤ 2^(16*u)
  have h := Nat.mul_le_mul_right (2^(3*u)) (Nat.lt_two_pow_self (n:=8*u+4)).le
  exact h.trans (by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); omega)

theorem scale_ge (s : ℕ) : s ≤ scale B s := by
  have h : s ≤ stepSize B*s := Nat.le_mul_of_pos_left _ (step_pos B)
  exact (show s ≤ 16*(stepSize B*s) by omega).trans Nat.lt_two_pow_self.le

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_EntryProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical initialization of the formula scheduler on a binary address -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords DescriptorSpace BurstRAM CursorBounds DyadicBudget
open IntegerMultiplication Code Carry Staff Strip CNFNetwork.InitialIncidence
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence (chooseEq)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)
open scoped Classical Fin.CommRing
noncomputable section

abbrev MemoryQuery := Tally × Bits.Word
abbrev memoryRegime : Regime MemoryQuery := ⟨size,send,Dom.base _⟩

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ExternalMemoryProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Latest-write lookup over the initialized descriptor memory -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM
open NearSquareRoot.InterchangeAffineMask
open _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask (eq_poly)
noncomputable section

abbrev CellBytes := Bits.Word × Bits.Word
abbrev WriteBytes := List CellBytes

def hits (q : Bits.Word × WriteBytes) : List Bits.Word :=
  (q.2.map fun p => bif eqWord (q.1,p.1) then [p.2] else []).flatten

theorem hits_poly : Poly hits := by
  have flag : Poly (fun p : Bits.Word × CellBytes => eqWord (p.1,p.2.1)) := (Easy.fst.pair (Easy.snd.compose Easy.fst)).poly.compose eq_poly
  have row : Poly (fun p : Bits.Word × CellBytes => bif eqWord (p.1,p.2.1) then [p.2.2] else []) :=
    Poly.choose flag (by fun_prop) (Code.Poly.const [])
  exact (Poly.push [] ([],[]) row).compose Easy.flatten.poly

def firstOr (q : List Bits.Word × Bits.Word) : Bits.Word := (q.1 ++ [q.2]).headD []

theorem firstOr_poly : Poly firstOr :=
  (Easy.fst.poly.app (by fun_prop)).compose (Iter.leader []).poly

/-- Return one native word from its address, the external log and the
already computed initial word. All input and output fields are binary. -/
def lookup (q : (Bits.Word × WriteBytes) × Bits.Word) : Bits.Word := firstOr (hits q.1,q.2)

theorem lookup_poly : Poly lookup := ((Easy.fst.poly.compose hits_poly).pair Easy.snd.poly).compose firstOr_poly

attribute [local irreducible] scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CallProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # External accesses, choice consumption and halts of a native descriptor call -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM StackInterpreter NativeGrid
noncomputable section

variable {p r k w : ℕ}

abbrev State (p : ℕ) := (Label (Phase p) × Bank) × (Bits.Word × WriteBytes) × Bits.Word
abbrev Read := (Tally × Bits.Word) × WriteBytes → Bits.Word

def live (pc : Fin p) (bank : Bank) (bits : Bits.Word) (log : WriteBytes) : State p :=
  ((⟨.running pc⟩,bank),(bits,log),[])

def finish (resume : Bool) (log : WriteBytes) (v : Bits.Word) : State p :=
  ((⟨bif resume then .returned else .accepted⟩,[]),([],log),v)

def fail : State p := ((⟨.failed⟩,[]),([],[]),[])

abbrev Args := (Tally × Bank) × Bits.Word × WriteBytes

def act (read : Read) (cb : ISA.Callback p r) (q : Args) : State p :=
  let grid := q.1.1
  let bank := q.1.2
  let bits := q.2.1
  let log := q.2.2
  let reg := fun j => get (ISA.Port.reg (k:=k) j) bank
  match cb with
  | .next pc => live pc bank bits log
  | .choose yes no => bif empty bits then fail else
      live (bif bits.headD false then yes else no) bank (tail bits) log
  | .read dst addr pc =>
    live pc (put (.reg (k:=k) dst) (bank,read ((grid,reg addr),log))) bits log
  | .write addr src pc => live pc bank bits ((reg addr,reg src)::log)
  | .returnState i => bif empty bits then finish true log (reg i) else fail
  | .accept => bif empty bits then finish false log [] else fail
  | .reject => fail

attribute [local fun_prop] put_poly empty_poly tail_poly

attribute [local irreducible] dispatch

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CallCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform bounds on every reachable bit representation in native replay -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM StackInterpreter NativeGrid
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (live)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (finish)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (fail)
noncomputable section

variable {w p r k : ℕ}

def capacity (p r k w m : ℕ) :=
  2*Fintype.card (Phase p) + (2*((w+1)*(m+1))+2)*Fintype.card (ISA.Port r k) +
    2*m + (4*w+4)*m + 2*w + 20

end
end OAI.Computability.MultitapeWeakETH.CallProgram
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

/-- Fuel for a formula-row publisher, equal to its instruction count plus one. -/
def publisherCap {g : ℕ} (R : FormulaRow g) := R.recipe.code.length+1

/-- Maximum fuel needed by any of the three header publishers at a substep. -/
def headerCap {a b : ℕ} (F : Shape) (p : Scalars.Pass a b) :=
  max (publisherCap (Scalars.advanceRow (.terminal a) p))
    (max (publisherCap (Scalars.advanceRow p (.terminal b)))
    (publisherCap (DescriptorHeads.publisher F)))

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPacketWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Evaluating each greedy packet in its own source memory

The old level scalars, incidence heads and table pointer are below the
greedy workspace. The six native workers preserve that prefix. Their
dynamic launch expressions consequently read the same inputs at each
stage, even after earlier workers have written the two directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyVisit

open BurstRAM Compression DescriptorSpace PhaseRecipe SourceTransport
open scoped Fin.CommRing

variable {w a g z : ℕ} {X : GreedyArena.ShrinkingState a g} {T : IncidenceDirectory w}
  {m : Memory w}

/-- Uniform fuel bound obtained by summing the fuel budgets of all greedy stages. -/
def maxFuel (a : ℕ) := (stages.map (fuel a)).sum

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDemandFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses read by the motif preparation calls

Every successful execution of the demand-energy scan, the repetition program
and the first-cover search probes only the input demand cells. The proof
tracks the energy scan's advancing cursor and the grid's public offsets and
also applies when comparison arithmetic wraps.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandFootprint

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.GridRAM (slot)

variable {w d t k : ℕ} {D : Type*}

/-- Modular address of an actual demand coordinate. -/
def demandCell (base : Word w) (d address : ℕ) : Prop :=
  ∃ i : Fin d, address = (base + (i.val : Word w)).val

end CompressorRecords.DemandFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineOrdinalForward
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The directory frame of a complete ordinal worker stream

Use the same single-call ready and memory invariants as the reverse row
decomposition. The private source fuel is extended to the outer cap
before applying that invariant. The ordinal and number of remaining
bursts determine which dispatcher guard applies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online

open BurstRAM

variable {d w : ℕ}
  {C : Catalog d}
  {i : Fin d}
  {pub : Fin (C i).params → Word w}
  {stop : Word w}
  {fuel cap N : ℕ}
  {inv : Word w → Memory w → Prop}
abbrev source_p0 (C : Catalog d) (i : Fin d) (pub : Fin (C i).params → Word w) :=
  ((C i).table.instantiate w pub).program

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ReaderEnumeration
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deterministic enumeration of the compressor's self-delimiting choices

Parse each fixed-length candidate once and accept only zero padding. This
gives a streaming sum even when valid codes have different lengths. The
canonical-padding check prevents repeated contributions to an exact count.
-/

namespace OAI.Computability.MultitapeWeakETH.ReaderEnumeration

open VPVNP.CompressorRecords Finset
variable {J R : Type} (parser : ChoiceReader J)

/-- The concrete acceptance test compares the suffix with zeroes. -/
def decode (bits : List Bool) : Option J :=
  (parser.read bits).bind fun (j,tail) =>
    if tail = List.replicate tail.length false then some j else none

end OAI.Computability.MultitapeWeakETH.ReaderEnumeration
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DescriptorProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The sparse formula descriptor program on the variable-count decision tapes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression CompressorRecords BurstRAM
open DyadicBudget
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

abbrev regime_p0 : Regime Tally := ⟨size,send,Dom.base _⟩

abbrev Candidate := Tally × Bits.Word

attribute [local irreducible] scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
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

open IntegerMultiplication Code VPVNP Compression PairSimulation
noncomputable section

abbrev Fields := List Tally × Bits.Word

/-- Widths are stored in outgoing arc order. The exclusive prefix sum
is the location of the first bit. -/
def slice (q : Fields × Tally) : Bits.Word :=
  let widths := q.1.1
  let start := (cutLists (q.2,widths)).1.flatten
  let len := Iter.pick [] (widths,q.2)
  (cutLists (len,(cutLists (start,q.1.2)).2)).1

/-- A vertex's fields are given by a list of outgoing ordinals followed by
the inverse images of its incoming ordinals. Both ends use the same bits. -/
def gather (q : Fields × List Tally) : Bits.Word := (q.2.map (fun i => slice (q.1,i))).flatten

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
open LocalHistory
noncomputable section

abbrev SlotQuery := (Tally × Tally) × List Tally

/-- The first ordinal and the degree give all outgoing ports in order.
Looking up those same ordinals in the inverse column gives the sources
of the incoming ports, including both incidences of any loop. -/
def slots (q : SlotQuery) : List Tally :=
  let out := (Iter.lineup q.1.2).map (fun i => q.1.1 ++ i)
  out ++ out.map (fun i => Iter.pick [] (q.2,i))

end
end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalColumns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scanning the two terminal incidence columns on binary tapes -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code Carry Staff Strip VPVNP BurstRAM Compression CompressorRecords PairSimulation
open NativeGrid LocalHistory
open scoped Fin.CommRing
noncomputable section

abbrev reg (X : Type) [Codec X] : Regime X := ⟨size,send,Dom.base _⟩

theorem capped_poly : Poly capped := by
  let ρ := reg (Bits.Word × Tally)
  have cap : Realizes ρ (fun q => q.2.length) := by
    change Poly (fun q : Bits.Word × Tally => tally q.2.length)
    simpa only [recover_tally] using (Easy.snd (X:=Bits.Word) (Y:=Tally)).poly
  have value : Figure ρ (fun q => Bits.value q.1) := ⟨_,Easy.fst.poly,fun _ => rfl⟩
  let b := Figure.of_spoken cap
  have small := value.variant b (value.compare_ b)
  apply Figure.pay (r:=ρ) (a:=fun q => min (Bits.value q.1) q.2.length) ?_ ((diameter _ cap).mono fun _ => min_le_right ..)
  simpa only [min_def_lt] using small

def address (q : Bits.Word × Tally) := Bits.short q.1.length (Bits.value q.1 + q.2.length)

theorem address_poly : Poly address := by
  let ρ := reg (Bits.Word × Tally)
  have a : Figure ρ (fun q => Bits.value q.1) := ⟨_,Easy.fst.poly,fun _ => rfl⟩
  have i : Realizes ρ (fun q => q.2.length) := by
    change Poly (fun q : Bits.Word × Tally => tally q.2.length)
    simpa only [recover_tally] using (Easy.snd (X:=Bits.Word) (Y:=Tally)).poly
  have w : Realizes ρ (fun q => q.1.length) := by
    change Poly (fun q : Bits.Word × Tally => tally q.1.length)
    have p := (Easy.ruler (Easy.fst (X:=Bits.Word) (Y:=Tally))).poly
    convert p using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    rw [← recover_tally (ruler q.1),ruler_length]
  exact (a.added (Figure.of_spoken i)).write w

variable {A : Type} [Codec A] (read : A × Bits.Word → Bits.Word)

abbrev Column (A : Type) := ((A × Bits.Word) × Tally) × Tally

/-- The input supplies the lookup context, start address, cap on each
decoded value, and the number of consecutive addresses to read. -/
def scan (q : Column A) :=
  (Iter.lineup q.2).map fun j => capped (read (q.1.1.1,address (q.1.1.2,j)),q.1.2)

end
end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The terminal directory on the sparse-volume grid -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression CompressorRecords
open BurstRAM CursorBounds DyadicBudget DescriptorSpace PairSimulation
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

abbrev DirectoryData := (Tally × Tally) × Bits.Word × Bits.Word

abbrev regime_p2 : Regime Tally := ⟨size,send,Dom.base _⟩

attribute [local irreducible] source scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalBanks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering both terminal graph columns from the descriptor's actual write log -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget
open DescriptorSpace PairSimulation LocalHistory TraversalRoles TraversalRows TerminalWords
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

attribute [local irreducible] source scale

abbrev LogQuery := Tally × WriteBytes
abbrev Banks := List Tally × List Tally

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ChildScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering a selected compressor node's ordered child list on tape -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression CompressorRecords BurstRAM
open PairSimulation LocalHistory TraversalRows TerminalWords
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open scoped Fin.CommRing
noncomputable section

abbrev RowIndex := (Bits.Word × Bits.Word) × Tally

def start (q : RowIndex) := Bits.short q.1.1.length (Bits.value q.1.1 + q.2.length*Bits.value q.1.2)

variable {A : Type} [Codec A] (read : A × Bits.Word → Bits.Word)

abbrev Query (A : Type) := ((A × Bits.Word) × Tally) × Tally

/-- The previous level's header publishes its count array, child array, and row stride.
The caller supplies one polynomial cap for both child counts and child ordinals. -/
def children (q : Query A) : List Tally :=
  let ctx := q.1.1.1
  let head := q.1.1.2
  let fetch (j : ℕ) := read (ctx,address (head,tally j))
  let cap := q.1.2
  let n := capped (read (ctx,address (fetch 24,q.2)),cap)
  scan read (((ctx,start ((fetch 25,fetch 26),q.2)),cap),n)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryField
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a child argument's incoming or outgoing field length -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM
open PairSimulation LocalHistory TerminalWords
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan (start)
open scoped Fin.CommRing
noncomputable section

variable {A : Type} [Codec A] (read : A × Bits.Word → Bits.Word)

abbrev FieldQuery (A : Type) := Query A × Tally

/-- The site and slot are unary. All pointer arithmetic uses the native word width.
Incoming slots follow the inverse permutation before consulting the width column. -/
def field (incoming : Bool) (q : FieldQuery A) : Tally :=
  let ctx := q.1.1.1.1
  let head := q.1.1.1.2
  let fetch (j : ℕ) := read (ctx,address (head,tally j))
  let row (base : Bits.Word) := address (start ((base,fetch 16),q.1.2),q.2)
  let width := fetch 20
  let pos := bif incoming then start ((width,read (ctx,row (fetch 19))),tally 1) else row width
  capped (read (ctx,pos),q.1.1.2)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the exact number of private bits for a child argument -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM
open PairSimulation LocalHistory TerminalWords
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open scoped Fin.CommRing
noncomputable section

variable {A : Type} [Codec A] [Inhabited A] (read : A × Bits.Word → Bits.Word)

/-- Read the degree once and add the widths of this child's incident slots on both sides. -/
def packetSize (D : ℕ) (q : Query A) : Tally :=
  let deg := capped (read (q.1.1.1,address (q.1.1.2,tally 16)),tally D)
  let side (d : Bool) := ((Iter.lineup deg).map fun j => field read d (q,j)).flatten
  side false ++ side true

end
end OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan
end

section
-- module Solutions.OAIQ684.VPVNP_PairRefreshHalfDecoder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the two independent arguments of a refresh node

The parent packet is read at its absolute DFS arena address. The unique old
half is parsed from the remaining choice tape in outgoing-then-incoming slot
order. Both operations use the state network's actual variable slot widths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.RefreshHalfDecoder

open BurstRAM Compression LocalHistory NodeArguments NodeArguments.ChildScan DFS
open scoped Fin.CommRing

variable {w a g endAddr : ℕ} (X : State a g) (u : X.network.Site)

/-- Total number of bits in the site's outgoing and incoming half-wire fields. -/
noncomputable def width := ∑ dir : Bool, ∑ j, X.halfWidth u dir j

end PairSimulation.RefreshHalfDecoder

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ChildPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separating the old child packets from the remaining private choices -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan

open IntegerMultiplication Code VPVNP Compression PairSimulation LocalHistory NodeArguments

/-- Reject a short candidate, then read each child argument at its actual width. -/
def splitPackets (q : List Tally × Bits.Word) : Option (List Bits.Word × Bits.Word) :=
  bif Iter.small (q.2,q.1.flatten) then none else some (Piecework.segment q.1 q.2)

theorem splitPackets_poly : Poly splitPackets := by
  have short := ((Easy.snd (X:=List Tally) (Y:=Bits.Word)).pair (Easy.fst.compose Easy.flatten)).compose Iter.small_easy
  exact Poly.choose short.poly (Code.Poly.const none) (Piecework.easy.compose Easy.some).poly

theorem segment_input (sizes : List Tally) (bits : Bits.Word) :
    (Piecework.segment sizes bits).1.flatten ++ (Piecework.segment sizes bits).2 = bits := by
  induction sizes generalizing bits with
  | nil => rfl
  | cons s sizes ih =>
    simp only [Piecework.segment,cutLists,List.flatten_cons,List.append_assoc,ih,List.take_append_drop]

theorem segment_sizes (sizes : List Tally) (bits : Bits.Word) (room : sizes.flatten.length ≤ bits.length) :
    (Piecework.segment sizes bits).1.map (tally ∘ List.length) = sizes := by
  induction sizes generalizing bits with
  | nil => rfl
  | cons s sizes ih =>
    simp only [List.flatten_cons,List.length_append] at room
    have next : sizes.flatten.length ≤ (bits.drop s.length).length := by simp only [List.length_drop]; omega
    simp only [Piecework.segment,cutLists,List.map_cons,Function.comp_apply,List.length_take,
      Nat.min_eq_left (show s.length≤bits.length by omega),recover_tally,ih _ next]

theorem segment_complete (rows : List Bits.Word) (tail : Bits.Word) :
    Piecework.segment (rows.map (tally ∘ List.length)) (rows.flatten ++ tail) = (rows,tail) := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,Piecework.segment,List.flatten_cons,List.append_assoc,Function.comp_apply,
      Piecework.cut_of_length _ x _ (tally_length _),ih]

theorem splitPackets_iff (sizes : List Tally) (bits : Bits.Word) (rows : List Bits.Word) (tail : Bits.Word) :
    splitPackets (sizes,bits) = some (rows,tail) ↔
      rows.map (tally ∘ List.length) = sizes ∧ bits = rows.flatten ++ tail := by
  constructor
  · intro ok
    have room : sizes.flatten.length ≤ bits.length := by
      by_contra! short
      simp only [splitPackets,Iter.small,decide_eq_true short,Bool.cond_true] at ok
      cases ok
    have eq : Piecework.segment sizes bits = (rows,tail) := by
      simpa only [splitPackets,Iter.small,decide_eq_false (Nat.not_lt.mpr room),Bool.cond_false,Option.some.injEq] using ok
    exact ⟨by simpa only [eq] using segment_sizes sizes bits room,by simpa only [eq] using (segment_input sizes bits).symm⟩
  · rintro ⟨rfl,rfl⟩
    have room : (rows.map (tally ∘ List.length)).flatten.length ≤ (rows.flatten ++ tail).length := by
      simp [List.length_flatten,List.map_map,Function.comp_def]
    simp only [splitPackets,Iter.small,decide_eq_false (Nat.not_lt.mpr room),Bool.cond_false,segment_complete]

end OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WordExpression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interpreting descriptor address expressions directly on bit tapes -/

namespace OAI.Computability.MultitapeWeakETH.WordExpression

open IntegerMultiplication Code Carry Staff Strip VPVNP RAMTape BurstRAM PrivateRAM
open StackInterpreter CompressorRecords PhaseRecipe
noncomputable section

abbrev Operands := Bits.Word × Bits.Word
abbrev regime (X : Type) [Codec X] : Regime X := ⟨size,send,Dom.base _⟩

/-- The fixed kernel's clock depends on the width of the first operand. -/
def ticks (q : Operands) := 40*(q.1.length+1)^2

theorem ticks_poly : Poly (fun q => tally (ticks q)) := by
  have w : Realizes (regime Operands) (fun q => q.1.length) := by
    change Poly (fun q : Operands => tally q.1.length)
    convert (Easy.ruler (Easy.fst (X:=Bits.Word) (Y:=Bits.Word))).poly using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    rw [← ruler_length q.1,recover_tally]
  let n := w.plus (Realizes.fix 1)
  change Realizes (regime Operands) ticks
  change Realizes (regime Operands) (fun q => 40*((q.1.length+1)^2))
  simpa only [pow_two] using (Realizes.fix 40).times (n.times n)

end
end OAI.Computability.MultitapeWeakETH.WordExpression
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenCode
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native loop control for absorbed shrinking fields

The public row count and ordered ID array are read from external memory.
Each ID selects one fixed-stride private slot; only the term's actual bit
width is guessed and written. Registers 0–4 are the private field mover.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkHiddenGuess

open BurstRAM PrivateRAM NodeArguments
open scoped Fin.CommRing

variable {W p r k : ℕ}

/-- Addresses and layout choices for one packed owner. The caller can
place the private slots at any base separated from its other scratch. -/
structure Args (W : ℕ) where
  /-- External word address of the first selected motif term record. -/
  termBase : Word W
  /-- Distance in external words between the starts of consecutive motif term records. -/
  termStride : Word W
  /-- The surviving layout of the selected terms. The width reader uses the opposite layout for
  absorbed fields. -/
  layout : Bool
  /-- Number of selector bits contributed to a hidden field by each repetition of its term. -/
  selectorBits : Word W
  /-- First private word address in the array of slots for guessed hidden fields. -/
  scratchBase : ℕ
  /-- Distance in private words between slots for consecutive dense hidden-field IDs. -/
  slotStride : ℕ
  /-- External base address of the table giving the number of hidden fields for each packed
  owner. -/
  countBase : ℕ
  /-- Ordinal of the packed site whose count and ordered row of hidden-field IDs the scan
  reads. -/
  owner : ℕ
  /-- External address where the array of owners' ordered hidden-field ID rows begins. -/
  rowBase : ℕ
  /-- Distance in external words from one packed owner's ID row to the next. -/
  rowStride : ℕ

/-- Start address of this owner's external ID row, computed as the row base plus the owner
ordinal times the row stride. -/
def Args.row (g : Args W) := g.rowBase + g.owner*g.rowStride

/-- Start address of the private bit slot for a dense hidden-field ID, computed as the scratch
base plus the ID times the slot stride. -/
def Args.slot (g : Args W) (id : ℕ) := g.scratchBase + id*g.slotStride

end PairSimulation.ShrinkHiddenGuess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading the published addresses used by the absorbed-field scan

The live old-level header contains the owner-count and ordered-row heads, the
term array's base and stride, and the selected layout. Stage constants use
the native binary literal compiler. The owner and private slot geometry come
from the enclosing node visit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkHiddenGuess.Header

open BurstRAM PrivateRAM CompressorRecords PhaseRecipe NodeArguments.ChildScan
open scoped Fin.CommRing

variable {W p r k : ℕ}

/-- Absolute old-level header cells in the completed external directory. -/
structure Published (g : Args W) (oldLevel : ℕ) (m : Memory W) : Prop where
  counts : m (oldLevel+31) = (g.countBase : Word W)
  rows : m (oldLevel+32) = (g.rowBase : Word W)
  term : m (oldLevel+36) = g.termBase
  stride : m (oldLevel+37) = g.termStride
  layout : m (oldLevel+38) = (g.layout.toNat : Word W)

end PairSimulation.ShrinkHiddenGuess.Header

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkHiddenRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the ID and bit width of an absorbed shrinking field -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkHidden

open IntegerMultiplication Code Carry Staff Strip VPVNP BurstRAM BurstRAM.PrivateRAM CompressorRecords
open PairSimulation ShrinkHiddenGuess PhaseRecipe NativeGrid
open scoped Fin.CommRing
noncomputable section

def ordinalWord (q : Bits.Word × Tally) := Bits.short q.1.length q.2.length

abbrev Query (A : Type) := ChildScan.Query A
abbrev Indexed (A : Type) := Query A × Tally

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkHiddenPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the typed absorbed edges from their private bit prefix -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkHidden

open IntegerMultiplication Code VPVNP Compression Compression.ShrinkMotif NetworkKernel
open CompressorRecords PairSimulation ShrinkHiddenGuess ShrinkHiddenSlots NativeGrid
open scoped Fin.CommRing
noncomputable section

abbrev Metadata := List (Bits.Word × Tally)
abbrev Parsed := List Bits.Word × Option (List Bits.Word × Bits.Word)

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HiddenLookup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addressing both ends of an absorbed wire in the parsed bit fields -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkHidden

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open CompressorRecords ShrinkHistoryRows NetworkKernel PairSimulation ShrinkHiddenSlots NativeGrid
open NearSquareRoot.InterchangeAffineMask
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (hits)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (firstOr)
open scoped Classical Fin.CommRing
noncomputable section

/-- Return the packet at a binary ID in the paired lists from the hidden-field parser. -/
def fetch (q : Bits.Word × List Bits.Word × List Bits.Word) : Bits.Word :=
  lookup ((q.1,zipFair [] [] q.2),[])

theorem fetch_poly : Poly fetch :=
  (((Easy.fst.poly.pair (Easy.snd.poly.compose (easy_zip [] []).poly))).pair (Code.Poly.const [])).compose lookup_poly

theorem lookup_cons (key id field : Bits.Word) (xs : WriteBytes) :
    lookup ((key,(id,field)::xs),[]) =
      (bif eqWord (key,id) then field else lookup ((key,xs),[])) := by
  by_cases h : Bits.value key = Bits.value id
  · have e : eqWord (key,id) = true := (eqWord_true _ _).2 h
    simp [lookup,hits,firstOr,e]
  · have e : eqWord (key,id) = false := Bool.eq_false_iff.2 fun c => h ((eqWord_true _ _).1 c)
    simp [lookup,hits,firstOr,e]

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing addresses in any selected chronological pass -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression CompressorRecords
open DyadicBudget BurstRAM DescriptorSpace
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

abbrev pointReg : Regime (Tally × Tally) := ⟨size,send,Dom.base _⟩

attribute [local irreducible] source scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading recursive child ordinals and role words directly from a terminal log -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget
open PairSimulation LocalHistory TraversalRows TraversalRoles DescriptorSpace
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open scoped Fin.CommRing
noncomputable section

abbrev HistoryPoint := LogQuery × Tally
abbrev HistorySite := HistoryPoint × Tally

attribute [local irreducible] source scale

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

/-- A node argument occupies its own bit tape, starting at offset zero. -/
def cell (q : Bits.Word × Bits.Word) : Bool :=
  Iter.pick false (q.1,capped (q.2,ruler q.1))

theorem cell_poly : Poly cell :=
  (Easy.fst.poly.pair ((Easy.snd.pair (Easy.ruler Easy.fst)).poly.compose capped_poly)).compose (Iter.facile false).poly

end
end OAI.Computability.MultitapeWeakETH.OperandSpan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_NamedPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A bit-tape implementation of the private old-child packet memory -/

namespace OAI.Computability.MultitapeWeakETH.NamedPackets

open IntegerMultiplication Code VPVNP BurstRAM BurstRAM.PrivateRAM PairSimulation NodeArguments
open NativeGrid TerminalWords
open scoped Fin.CommRing
noncomputable section

abbrev Bank := List Bits.Word × List Bits.Word
abbrev Input := (Bank × Bits.Word) × Bits.Word

end
end OAI.Computability.MultitapeWeakETH.NamedPackets
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkRoleMapWitness
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Syntactic acceptance at the resident shrinking maps

Once a parent has chosen its placed old halves and its owned hidden fields,
the remaining kernel choices are exactly the local entry witnesses at its
resident motif parties. Each passing entry has one choice and each failing
entry has none, regardless of the specialized values of the parameters.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkRole.MapWitness

open Compression Compression.PackingData Compression.ShrinkMotif NetworkKernel LocalHistory
open MotifBlocks MotifConversion MotifGrid MotifDemandPadding MotifSelector
open CompressorRecords

variable {K R : Type*} [Field K] [CommRing R] {S : BlockSchedule K} (B : S.Templates)
  (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps) {g : ℕ}

local notation "a" => S.degreeExponent i.castSucc
local notation "b" => S.degreeExponent i.succ
variable (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
  (sel : X.ShrinkSelection B.shrink)
/-- Classical equality on base vertices for enumerating the resident shrinking maps at a chosen
site. -/
noncomputable local instance instDecidableEqBase : DecidableEq X.Base := Classical.decEq _

noncomputable abbrev layout :=
  X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth sel

noncomputable abbrev supplyWidth (motif : X.packingData.Motif) :=
  X.packingData.shrinkSupplyWidths X.shrinkNumber X.packingWidth B.shrink motif (sel motif)

noncomputable abbrev output :=
  let d := 2 ^ S.degreeExponent i.castSucc
  let l := layout B i X sel
  X.packingData.shrinkOutput l (subdivisions d (2 * d + 1) (2 ^ S.degreeExponent i.succ))
    (fun m t => supplyWidth B i X sel m (l, t)) (X.shrinkStateIndex (S.shrink i) l)

local notation "P" => X.packingData
local notation "lay" => layout B i X sel
local notation "width" => supplyWidth B i X sel
local notation "subd" => subdivisions (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b)

variable (v : (X.Base × BitWord (packingTagBits (2 ^ S.degreeExponent i.castSucc))) × BitWord g)
variable (old : Placed (X.packingData.shrinkPlace (layout B i X sel) ∘ X.packingInputIso.site.symm)
  X.network.Half v)
variable (new : (output B i X sel).Half v)
variable (hidden : Placed (X.packingData.shrinkInternalOwner (layout B i X sel))
  (internalLabel (supplyWidth B i X sel) (layout B i X sel)) v)

def pullPlaced {N Y : Network} {U : Type} (iso : N.Iso Y) (place : N.Site → U)
    (site : U) (h : Placed (place ∘ iso.site.symm) Y.Half site) : Placed place N.Half site :=
  fun u hu => iso.pullHalf u (h (iso.site u) (by simpa only [Function.comp_apply,
    Equiv.symm_apply_apply] using hu))

/-- Pull the placed old halves back to the coordinates used in the actual motif calls. -/
noncomputable def placedOld :
    Placed ((P).shrinkPlace lay) ((P).oldWireNetwork X.packingWidth).Half v :=
  pullPlaced X.packingInputIso ((P).shrinkPlace lay) v old

set_option maxHeartbeats 2000000 in
-- The six-party coordinates unfold the selected term layout.
/-- The real local demand and supply coordinates, in the selected row's six-party layout. -/
noncomputable def input (q : (P).ResidentMap lay v) : EntryInput B.shrink :=
  ⟨(P).shrinkDemandWidths X.shrinkNumber X.packingWidth q.1.1, (sel q.1.1).val, q.1.2,
    (P).shrinkLocalDemandArg (State.two_le_packingColors a) (Nat.two_pow_pos a)
      X.shrinkNumber X.shrinkOrder X.packingWidth lay q.1.1 q.1.2
      (q.2.symm ▸ placedOld B i X sel v old),
    (P).shrinkLocalSupplyArg lay subd width (X.shrinkStateIndex (S.shrink i) lay)
      (S.shrink i).count_pos q.1.1 q.1.2 (q.2.symm ▸ hidden) (q.2.symm ▸ new)⟩

/-- The label sequence returned by the metered entry interpreter, including repetitions. -/
noncomputable def names (arg : EntryInput B.shrink) :
    Option (List (parameterData B.shrink).Entry) :=
  (runEntry B.shrink demandMass_pos arg.demand arg.payload arg.party
    (MotifEntry.demandBits demandSource demandTarget arg.party arg.demandBits)
    (mapHalf supply (fun _ => MotifEntry.inputBits) arg.supplyBits)).1

theorem choice_iff {L : Type} [Fintype L] {n : ℕ} (κ : L → R)
    (idx : Option (Fin n → L)) :
    Nonempty (entryWitness κ idx).Choice ↔ (idx.map List.ofFn).isSome = true := by
  cases idx with
  | none => exact ⟨fun ⟨c⟩ => c.elim, by simp⟩
  | some t => exact ⟨fun _ => rfl, fun _ => ⟨()⟩⟩

theorem choice_subsingleton {L : Type} [Fintype L] {n : ℕ} (κ : L → R)
    (idx : Option (Fin n → L)) : Subsingleton (entryWitness κ idx).Choice := by
  cases idx with
  | none => exact inferInstanceAs (Subsingleton Empty)
  | some t => exact inferInstanceAs (Subsingleton Unit)

local notation "calls" => input B i X sel v old new
local notation "witness" => B.shrinkPassWitnesses f hf i rfl X sel v old new
noncomputable abbrev index (arg : EntryInput B.shrink) :=
  entry B.shrink demandMass_pos arg.demand arg.payload arg.party arg.demandBits arg.supplyBits
local notation "entries" => fun h q => index B (calls h q)

theorem names_eq (arg : EntryInput B.shrink) :
    names B arg =
      (entry B.shrink demandMass_pos arg.demand arg.payload arg.party
        arg.demandBits arg.supplyBits).map List.ofFn :=
  runEntry_list B.shrink demandMass_pos arg.demand arg.payload arg.party
    arg.demandBits arg.supplyBits

set_option maxHeartbeats 2500000 in
-- The witness type unfolds the scheduled state reindexing and product of the resident entries.
/-- A fixed hidden assignment extends to exactly one scheduled kernel choice
if and only if all its resident interpreter calls succeed. -/
theorem unique_iff :
    (∃! x : (witness).Choice, x.1 = hidden) ↔
      ∀ q : (P).ResidentMap lay v, (names B (calls hidden q)).isSome = true := by
  let κ := f ∘ Sum.inl
  let idx := entries
  change (∃! x : (h : _) × ((q : (P).ResidentMap lay v) → (entryWitness κ (idx h q)).Choice),
    x.1 = hidden) ↔ _
  constructor
  · rintro ⟨⟨h, maps⟩, rfl, _⟩ q
    rw [names_eq]
    exact (choice_iff κ (idx h q)).mp ⟨maps q⟩
  · intro all
    have exist (q) : Nonempty (entryWitness κ (idx hidden q)).Choice :=
      (choice_iff κ _).mpr (names_eq B (calls hidden q) ▸ all q)
    refine ⟨⟨hidden, fun q => (exist q).some⟩, rfl, ?_⟩
    rintro ⟨h, maps⟩ rfl
    congr 1
    funext q
    exact (choice_subsingleton κ _).allEq ..

set_option maxHeartbeats 2500000 in
-- The chosen kernel is elaborated in the common parameter alphabet.
theorem exists_iff :
    (∃ x : (witness).Choice, x.1 = hidden) ↔
      ∀ q : (P).ResidentMap lay v, (names B (calls hidden q)).isSome = true := by
  constructor
  · rintro ⟨⟨h, maps⟩, rfl⟩ q
    rw [names_eq]
    exact (choice_iff (f ∘ Sum.inl) ((entries) h q)).mp ⟨maps q⟩
  · intro pass
    exact ((unique_iff B f hf i X sel v old new hidden).mpr pass).exists

end PairSimulation.ShrinkRole.MapWitness

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PlacedMemory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The private memory containing a placement fiber's independent child packets -/

namespace OAI.Computability.MultitapeWeakETH.NamedPackets

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid
open _root_.OAI.Computability.MultitapeWeakETH.ShrinkHidden (ordinalWord)
open scoped Classical Fin.CommRing
noncomputable section

/-- Convert the ordered unary child identifiers to keys of the level's native width. -/
def keys (q : Bits.Word × List Tally) := q.2.map fun j => ordinalWord (q.1,j)

end
end OAI.Computability.MultitapeWeakETH.NamedPackets
end

section
-- module Solutions.OAIQ684.NearSquareRoot_PrecisionPlacedSlot
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Phase queries in a borrowing batch on a padded physical block -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Code.Task Strip Staff Carry Grid

/-- The physical lookup can yield no local address. This case instruction
inspects the root of the encoded option, then evaluates the payload branch. -/
theorem easyOption {X Y : Type} [Codec X] [Codec Y] (d : Y) (f : X → Y)
    (F : Easy f) : Easy (fun o : Option X ↦ o.elim d f) := by
  have q : Easy (fun p : Bool × X ↦ f p.2) := Easy.snd.compose F
  obtain ⟨c,C,hc⟩ := q
  refine ⟨splitRoot 0 (fun _ ↦ Task.prepare 0 (send d)) (.join (pack 0) c),
    C+5*(send d).count+7, fun x env r ↦ ?_⟩
  cases x with
  | none =>
    refine (fits_bit (b := false) (c := fun _ ↦ Task.prepare 0 (send d))
      (fits_prepare _ _ _ _)).mono ?_
    simp only [size_none,Nat.add_mul]
    omega
  | some y =>
    have hh := hc (true,y) env r
    refine (fits_pair ((fits_pack _ _ _ _ _).join hh)).mono ?_
    simp only [size_some,size_prod,size_bit,Nat.add_mul]
    rw [show 1 + Code.size y + 1 + 1 = Code.size y + 2 + 1 by omega]
    omega

end PhaseTable

end NearSquareRoot
end Computability
end OAI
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

theorem bind_poly {X A Z : Type} [Codec X] [Codec A] [Codec Z] (fallback : A)
    {key : X → Option A} {f : X × A → Option Z} (hk : Poly key) (hf : Poly f) :
    Poly (fun q => (key q).bind (fun a => f (q,a))) := by
  let someKey := hk.compose (NearSquareRoot.PhaseTable.easyOption false (fun _ => true) (Easy.const true)).poly
  let item := hk.compose (NearSquareRoot.PhaseTable.easyOption fallback id Easy.identity).poly
  have out := Poly.choose someKey ((Poly.identity.pair item).compose hf) (Code.Poly.const none)
  convert out using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  cases key q <;> rfl

abbrev SharedQuery := Candidate × Bits.Word
abbrev SharedData := (WriteBytes × Banks) × Bits.Word

attribute [local irreducible] source scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryChildBank
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading keyed private child packets from the native chronological row -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression BurstRAM CompressorRecords DescriptorSpace PairSimulation LocalHistory
open TraversalRows TraversalRoles NetworkKernel DyadicBudget NodeArguments.ChildScan
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical Fin.CommRing
noncomputable section

abbrev ChildResult := (List Tally × NamedPackets.Bank) × Bits.Word

attribute [local irreducible] source scale executeLevels levelLayer

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial bit-tape reads of the finite motif table coordinates -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code Carry Staff Strip VPVNP StackInterpreter
noncomputable section

abbrev Input := Bits.Word × Tally

/-- The offset is unary, the field width belongs to the fixed finite motif, and a missing
high bit contributes zero. The machine returns an index into the finite parameter table. -/
def read : (a : ℕ) → Input → Label (Fin (2^a))
  | 0,_ => ⟨0⟩
  | a+1,q => digit a (Iter.pick false q,read a (q.1,()::q.2))

theorem read_poly (a : ℕ) : Poly (read a) := by
  induction a with
  | zero => exact Code.Poly.const _
  | succ a ih =>
    have next : Poly (fun q : Input => (q.1,()::q.2)) := by fun_prop
    exact (((Iter.facile false).poly.pair (next.compose ih)).compose (Easy.finite (digit a)).poly)

theorem probe {w : ℕ} (x : Fin w → Bool) (start : ℕ) :
    Iter.pick false (List.ofFn x,tally start) = MotifEntry.paddedBit x start := by
  by_cases h : start<w
  · simpa only [MotifEntry.paddedBit,dite_eq_left h] using Iter.entry x ⟨start,h⟩ false
  · simp [Iter.pick,MotifEntry.paddedBit,h,List.drop_eq_nil_of_le (show (List.ofFn x).length ≤ start by simpa using Nat.le_of_not_gt h)]

theorem read_eq {w : ℕ} (x : Fin w → Bool) (a start : ℕ) :
    (read a (List.ofFn x,tally start)).val = MotifEntry.fieldIndex x start a := by
  induction a generalizing start with
  | zero => rfl
  | succ a ih =>
    apply Fin.ext
    change (Iter.pick false (List.ofFn x,tally start)).toNat + 2*(read a (List.ofFn x,()::tally start)).val.val = _
    rw [probe,← tally_succ,ih]
    rfl

abbrev reg_p1 : Regime ((Bits.Word × Tally) × Tally) := ⟨size,send,Dom.base _⟩

/-- Start of copy i in a run of fixed-width fields above a variable payload. -/
def copy (a : ℕ) (q : (Bits.Word × Tally) × Tally) :=
  read a (q.1.1,tally (q.1.2.length+a*q.2.length))

theorem copy_poly (a : ℕ) : Poly (copy a) := by
  have base : Realizes reg_p1 (fun q => q.1.2.length) := by
    change Poly (fun q : (Bits.Word × Tally) × Tally => tally q.1.2.length)
    simpa only [recover_tally] using (Easy.fst (Y:=Tally) |>.compose (Easy.snd (X:=Bits.Word) (Y:=Tally))).poly
  have num : Realizes reg_p1 (fun q => q.2.length) := by
    change Poly (fun q : (Bits.Word × Tally) × Tally => tally q.2.length)
    simpa only [recover_tally] using (Easy.snd (X:=Bits.Word × Tally) (Y:=Tally)).poly
  exact ((Easy.fst.compose Easy.fst).poly.pair (base.plus ((Realizes.fix a).times num))).compose (read_poly a)

theorem copy_tag {u a v : ℕ} (x : Fin (v+u*a) → Bool) (i : Fin u) :
    (copy a ((List.ofFn x,tally v),tally i.val)).val = MotifEntry.readTag x i := by
  simp only [copy,tally_length,read_eq,MotifEntry.readTag]

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifSelectors
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding the motif selectors carried above a supply payload -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP StackInterpreter MotifSelector
noncomputable section

/-- Every copy reads its own fixed-width tag, including when that width is zero. -/
def tags (a : ℕ) (q : (Bits.Word × Tally) × Tally) :=
  (Iter.lineup q.2).map fun j => copy a (q.1,j)

theorem tags_poly (a : ℕ) : Poly (tags a) :=
  (Easy.fst.poly.pair (Easy.snd.poly.compose Iter.poly_line)).compose (Poly.push ([],[]) [] (copy_poly a))

theorem tags_eq {u a v : ℕ} (x : Fin (v+u*a) → Bool) :
    tags a ((List.ofFn x,tally v),tally u) = List.ofFn fun i : Fin u => Label.mk (MotifEntry.readTag x i) := by
  simp only [tags,Iter.lined,List.map_ofFn,Function.comp_def]
  exact congrArg List.ofFn (funext fun i => Label.ext (copy_tag x i))

variable {S : Type}
  [Fintype S]
  {a : ℕ}
  (table : List S)
  (code : S ↪ _root_.OAI.Computability.VPVNP.MotifSelector.Word a)

/-- A missing tag rejects the entire sequence, while repeated selectors retain their
positions. Each search is in the same finite motif table for every input size. -/
def decodeTags (ts : List (Label (_root_.OAI.Computability.VPVNP.MotifSelector.Word a))) : Option (List (Label S)) :=
  let val (x : Label (_root_.OAI.Computability.VPVNP.MotifSelector.Word a)) := (MotifEntry.decode table code x.val).map Label.mk
  bif ts.any (fun x => (val x).isNone) then none else some ((ts.map (fun x => (val x).toList)).flatten)

theorem decodeTags_poly : Poly (decodeTags table code) := by
  let val (x : Label (_root_.OAI.Computability.VPVNP.MotifSelector.Word a)) := (MotifEntry.decode table code x.val).map Label.mk
  have bad := CNFNetwork.SiteCheck.any_poly (fun x => (val x).isNone) (Easy.finite _).poly
  have names := ((Poly.maps _ (Easy.finite (fun x => (val x).toList)).poly).compose Easy.flatten.poly).compose Easy.some.poly
  exact Poly.choose bad (Code.Poly.const none) names

omit [Fintype S] in
theorem decodeTags_eq {u : ℕ} (t : Fin u → _root_.OAI.Computability.VPVNP.MotifSelector.Word a) :
    decodeTags table code (List.ofFn fun i => Label.mk (t i)) =
      (MotifEntry.selectors? table code t).map (fun seq => List.ofFn fun i => Label.mk (seq i)) := by
  let d (i : Fin u) := MotifEntry.decode table code (t i)
  by_cases h : ∀ i, (d i).isSome = true
  · let seq (i : Fin u) := (d i).get (h i)
    have e (i : Fin u) : d i = some (seq i) := (Option.some_get (h i)).symm
    have tags : MotifEntry.selectors? table code t = some seq := by
      simp only [MotifEntry.selectors?,Vector.getElem_ofFn]
      exact dite_eq_left h
    rw [tags]
    have none : ((List.ofFn fun i => Label.mk (t i)).any (fun x => ((MotifEntry.decode table code x.val).map Label.mk).isNone)) = false := by
      apply List.any_eq_false.mpr
      intro z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      change ¬ ((d i).map Label.mk).isNone = true
      simp [e]
    have found (i : Fin u) : MotifEntry.decode table code (t i) = some (seq i) := e i
    simp only [decodeTags,none,Bool.cond_false,List.map_ofFn,Function.comp_def,found,Option.map_some,Option.toList_some,Option.some.injEq]
    rw [show (List.ofFn fun i : Fin u => [Label.mk (seq i)]) = (List.ofFn fun i => Label.mk (seq i)).map (fun x => [x]) by simp only [List.map_ofFn,Function.comp_def]]
    have join (xs : List (Label S)) : (xs.map (fun x => [x])).flatten = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons,List.flatten_cons,List.singleton_append,ih]
    exact join _
  · obtain ⟨i,invalid⟩ := not_forall.mp h
    have miss : d i = none := by cases hit : d i <;> simp_all
    have tags : MotifEntry.selectors? table code t = none := by
      simp only [MotifEntry.selectors?,Vector.getElem_ofFn]
      exact dite_eq_right h
    rw [tags]
    have someBad : ((List.ofFn fun j => Label.mk (t j)).any (fun x => ((MotifEntry.decode table code x.val).map Label.mk).isNone)) = true := by
      apply List.any_eq_true.mpr
      exact ⟨⟨t i⟩,List.mem_ofFn.mpr ⟨i,rfl⟩,by change ((d i).map Label.mk).isNone=true; simp [miss]⟩
    simp only [decodeTags,someBad,Bool.cond_true,Option.map_none]

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite dependent tables for a fixed motif -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code StackInterpreter
open scoped Classical
noncomputable section

variable {X I Q : Type} [Codec X]

/-- A conjunction over a fixed finite set of ports compiles even when the operand
strings and the offsets tested at each port depend on the input. -/
theorem all_poly [Fintype I] (test : I → X → Bool) (p : ∀ i, Poly (test i)) :
    Poly (fun x => decide (∀ i, test i x = true)) := by
  have list (is : List I) : Poly (fun x => decide (∀ i ∈ is, test i x = true)) := by
    induction is with
    | nil => simpa only [List.not_mem_nil,Bool.false_eq_true,false_implies,implies_true,decide_true] using
        (Code.Poly.const (X:=X) true)
    | cons i is ih =>
      convert Poly.choose (p i) ih (Code.Poly.const false) using 1
      all_goals try with_reducible_and_instances rfl
      funext x
      cases eq : test i x <;> simp [eq]
  simpa using list Finset.univ.toList

/-- To produce an index in a fixed finite parameter table it suffices to test
equality against each of its entries in polynomial time. -/
theorem index_poly [Fintype Q] [Nonempty Q] (index : X → Q)
    (test : ∀ j, Poly (fun x => decide (index x = j))) : Poly (fun x => Label.mk (index x)) := by
  let none : Q := Classical.arbitrary Q
  have scan (js : List Q) : Poly (fun x => Label.mk (if index x ∈ js then index x else none)) := by
    induction js with
    | nil => simpa using (Code.Poly.const (X:=X) (Label.mk none))
    | cons j js ih =>
      convert Poly.choose (test j) (Code.Poly.const (Label.mk j)) ih using 1
      all_goals try with_reducible_and_instances rfl
      funext x
      by_cases eq : index x=j <;> simp [eq]
  simpa using scan Finset.univ.toList

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifPorts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronized selector sequences on the incident supply wires -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP MotifSelector StackInterpreter
open scoped Classical
noncomputable section

/-- Equality of strings over an arbitrary fixed finite alphabet. -/
theorem listEq_poly (A : Type) [Codec A] [FiniteState A] [DecidableEq A] :
    Poly (fun q : List A × List A => decide (q.1=q.2)) := by
  let := Fintype.ofFinite A
  let mask (t : A) (xs : List A) := xs.map fun x => decide (x=t)
  have mp (t : A) : Poly (mask t) := Poly.maps _ (Easy.finite _).poly
  have col (t : A) := ((Easy.fst.poly.compose (mp t)).pair (Easy.snd.poly.compose (mp t))).compose NearSquareRoot.Benes.easyWordEq.poly
  convert all_poly (fun t (p : List A × List A) => decide (mask t p.1 = mask t p.2)) col using 1
  all_goals try with_reducible_and_instances rfl
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun e t => congrArg (mask t) e,same_masks p.1 p.2⟩

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifSupply
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the selector and synchronization phase of a local motif map -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP StackInterpreter MotifSelector
open scoped Classical
noncomputable section

def fetch {I A : Type} [Fintype I] (d : A) (i : I) (xs : List A) : A := Iter.pick d (xs,tally ((Fintype.equivFin I) i).val)

theorem fetch_poly {I A : Type} [Fintype I] [Codec A] (d : A) (i : I) : Poly (fetch d i) :=
  (Poly.identity.pair (Code.Poly.const _)).compose (Iter.facile d).poly

theorem fetch_bank {I A : Type} [Fintype I] (d : A) (i : I) (f : I → A) : fetch d i (bank f) = f i := by
  unfold fetch bank
  rw [Iter.entry,Equiv.symm_apply_apply]

abbrev SupplyInput := List (Bits.Word × Tally) × Tally

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifCopies
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checking selected payload totals and locating the fields of one copy -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP MotifSelector StackInterpreter
open scoped Classical
noncomputable section

variable {E S : Type} [Fintype E] [Fintype S] (w : S → E → ℕ)

def widths (e : E) (ts : List (Label S)) := ts.map fun t => tally (w t.val e)

omit [Fintype E] in
theorem widths_poly (e : E) : Poly (widths w e) := Poly.maps _ (Easy.finite _).poly

def start (e : E) (q : List (Label S) × Tally) := (widths w e ((cutLists q.swap).1)).flatten

omit [Fintype E] in
theorem start_poly (e : E) : Poly (start w e) :=
  ((easy_cut Easy.exchange).fstCompose.poly.compose (widths_poly w e)).compose Easy.flatten.poly

omit [Fintype E] [Fintype S] in
theorem start_eq {u : ℕ} (seq : Fin u → S) (e : E) (i : Fin u) :
    start w e (List.ofFn (fun l => Label.mk (seq l)),tally i.val) = tally (MotifEntry.offset (fun l => w (seq l) e) i) := by
  unfold start widths
  rw [← recover_tally (_ : List Tally).flatten]
  simp only [Prod.swap,cutLists,tally_length,← Fin.ofFn_take_eq_take_ofFn i.isLt.le,List.map_ofFn,
    Function.comp_def,List.length_flatten,List.sum_ofFn,Fin.take,MotifEntry.offset]

def totals (q : List Tally × List (Label S)) : Bool :=
  decide (∀ e : E, (fetch [] e q.1).length = (widths w e q.2).flatten.length)

theorem totals_poly : Poly (totals w) := by
  have each (e : E) := ((Easy.fst.poly.compose (fetch_poly ([] : Tally) e)).pair ((Easy.snd.poly.compose (widths_poly w e)).compose Easy.flatten.poly)).compose Iter.linked.poly
  convert all_poly _ each using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  apply Bool.eq_iff_iff.mpr
  simp [totals]

omit [Fintype S] in
theorem totals_eq {u : ℕ} (seq : Fin u → S) (v : E → ℕ) :
    totals w (bank (fun e => tally (v e)),List.ofFn (fun i => Label.mk (seq i))) =
      decide (∀ e, v e = totalWidth w seq e) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  simp only [totals,decide_eq_true_eq,fetch_bank,tally_length,widths,List.map_ofFn,Function.comp_def,List.length_flatten,List.sum_ofFn,totalWidth]

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifArguments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reconstructing both finite coordinates of a motif lookup -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP StackInterpreter MotifSelector
open scoped Classical
noncomputable section

variable {D J : Type} (src dst : D → J) (j : J)

variable [Fintype D] [DecidableEq J]
theorem assemble_poly {A : D → Type} [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] {X : Type} [Codec X]
    (z : ∀ p : Ends src dst j, X → A (wire src dst j p)) (p : ∀ e, Poly (fun x => Label.mk (z e x))) :
    Poly (fun x => Label.mk (assemble src dst j (fun e => z e x))) := by
  apply index_poly
  intro ref
  let r (e : Ends src dst j) : A (wire src dst j e) := match e with
    | .inl e => ref.1 e.val e.prop
    | .inr e => ref.2 e.val e.prop
  have test (e : Ends src dst j) := (p e).compose (Easy.finite (fun t : Label (A (wire src dst j e)) => decide (t.val = r e))).poly
  convert all_poly _ test using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro eq e
    cases e with
    | inl e => exact congrArg (fun h => h.1 e.val e.prop) eq
    | inr e => exact congrArg (fun h => h.2 e.val e.prop) eq
  · intro eq
    exact Prod.ext (funext fun e => funext fun h => eq (.inl ⟨e,h⟩))
      (funext fun e => funext fun h => eq (.inr ⟨e,h⟩))

def demandInput {u : ℕ} {b : D → ℕ} (d : MotifEntry.DemandBits src dst b j) (i : Fin u) :=
  (bank (fun p : Ends src dst j => match p with
    | .inl e => List.ofFn (d.1 e.val e.prop)
    | .inr e => List.ofFn (d.2 e.val e.prop)),tally i.val)

def demand (a : D → ℕ) (q : List Bits.Word × Tally) : Label (MotifDemandPadding.HalfBits src dst a j) :=
  ⟨assemble src dst j (fun p => (copy (a (wire src dst j p)) ((fetch [] p q.1,[]),q.2)).val)⟩

theorem demand_poly (a : D → ℕ) : Poly (demand src dst j a) := by
  apply assemble_poly
  intro p
  have get := (Easy.fst (X:=List Bits.Word) (Y:=Tally)).poly.compose (fetch_poly ([] : Bits.Word) p)
  exact ((get.pair (Code.Poly.const ([] : Tally))).pair Easy.snd.poly).compose (copy_poly _)

theorem demand_eq {u : ℕ} {b : D → ℕ} (a : D → ℕ) (d : MotifEntry.DemandBits src dst b j) (i : Fin u) :
    (demand src dst j a (demandInput src dst j d i)).val = MotifEntry.demandFields src dst a i j d := by
  apply Prod.ext <;> funext e he <;>
    simp only [demand,assemble,demandInput,fetch_bank,wire,Sum.elim_inl,Sum.elim_inr,copy,tally_length,List.length_nil,
      Nat.zero_add,read_eq,MotifEntry.demandFields]

variable {E S : Type} [Fintype E] [Fintype S] (G : Supply J E) (w : S → E → ℕ)
abbrev Argument := (SupplyInput × List (Label S)) × Tally

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed polynomial-time tape program for the grouped motif lookup -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP MotifSelector StackInterpreter
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical
noncomputable section

abbrev MapInput := (List Bits.Word × SupplyInput) × List Tally
abbrev Ready (S : Type) := MapInput × List (Label S)
abbrev Position (S : Type) := Ready S × Tally

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifAdmission
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the fixed motif's admission data from unary demand widths -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP StackInterpreter Carry Strip Staff
open scoped Classical
noncomputable section

variable {D : Type} [Fintype D] (p : D → ℚ)
abbrev reg_p0 : Regime Widths := ⟨size,send,Dom.base _⟩

def raw (xs : Widths) (i : D) := (fetch [] i xs).length

theorem width_nat (i : D) : Realizes reg_p0 (fun xs => raw xs i) := by
  change Poly (fun xs : Widths => tally (fetch [] i xs).length)
  simpa only [recover_tally] using fetch_poly ([] : Tally) i

theorem energy_nat : Realizes reg_p0 (fun xs => MotifAdmission.energy p (raw xs)) := by
  have sum (s : Finset D) : Realizes reg_p0 (fun xs => ∑ i ∈ s, MotifAdmission.weight p i * (raw xs i)^2) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Realizes.fix (r:=reg_p0) 0)
    | insert i s hi ih =>
      have e := (Realizes.fix (r:=reg_p0) (MotifAdmission.weight p i)).times ((width_nat i).times (width_nat i))
      simpa only [Finset.sum_insert hi,pow_two] using e.plus ih
  exact sum Finset.univ

theorem copies_poly (L : ℕ) : Poly (fun xs : Widths => tally (MotifAdmission.copies p (raw xs) L)) := by
  let e (xs : Widths) := MotifAdmission.energy p (raw xs)
  let d := L^2*MotifAdmission.denominator p
  have en : Realizes reg_p0 e := energy_nat p
  have quotient := (en.minused (Realizes.fix 1)).dividing (Realizes.fix d)
  have root : Realizes reg_p0 (fun xs => ((e xs-1)/d).sqrt) :=
    (Figure.of_spoken quotient).rooted.pay ((diameter _ quotient).mono fun _ => Nat.sqrt_le_self _)
  have pos : Poly (fun xs : Widths => decide (0<e xs)) := by
    simpa only [Iter.small,List.length_nil,tally_length] using ((Code.Poly.const ([] : Tally)).pair (show Poly (fun xs => tally (e xs)) from en)).compose Iter.small_easy.poly
  have result := Poly.choose pos (show Poly (fun xs : Widths => tally (((e xs-1)/d).sqrt+1)) from root.plus (Realizes.fix 1))
    (Code.Poly.const (tally 0))
  convert result using 1
  all_goals try with_reducible_and_instances rfl
  funext xs
  change tally (MotifAdmission.ceilRoot (e xs) d) = _
  by_cases h : e xs=0 <;> simp [MotifAdmission.ceilRoot,MotifAdmission.floorRoot_eq,h,Nat.pos_of_ne_zero]

theorem covers_poly (z : D → ℚ) :
    Poly (fun xs : Widths => decide (∀ i, MotifAdmission.coversCoordinate p (raw xs) i (z i) = true)) := by
  apply all_poly
  intro i
  by_cases h : 0≤z i
  · let u := (width_nat i).times (Realizes.fix (z i).den)
    have left := (u.times u).times (Realizes.fix (MotifAdmission.denominator p))
    have right := (energy_nat p).times (Realizes.fix ((z i).num.natAbs^2))
    have lt := ((show Poly (fun xs => tally (MotifAdmission.energy p (raw xs)*(z i).num.natAbs^2)) from right).pair
      (show Poly (fun xs => tally ((raw xs i*(z i).den)*(raw xs i*(z i).den)*MotifAdmission.denominator p)) from left)).compose Iter.small_easy.poly
    convert lt.compose Iter.negate.poly using 1
    all_goals try with_reducible_and_instances rfl
    funext xs
    apply Bool.eq_iff_iff.mpr
    simp [MotifAdmission.coversCoordinate,h,Iter.small,pow_two]
  · simpa [MotifAdmission.coversCoordinate,h] using (Code.Poly.const (X:=Widths) false)

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifFixed
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A bit-time interpreter for both fixed motif blocks -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP StackInterpreter MotifBlocks MotifGrid MotifConversion MotifSelector
open PairSimulation LocalHistory
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical
noncomputable section

variable {k J D E : Type} [Field k] [Fintype J] [Fintype D] [Fintype E] [DecidableEq J]
  {a b : D → J} {P : Supply J E} {p : D → ℚ} {q : E → ℚ} {H H' : ℝ}
  (B : FixedBlock k a b P (realWidths p) (realWidths q) H H') (hp : ∀ i, 0 < p i)

abbrev FixedInput (J : Type) := ((Widths × Label J) × List Bits.Word) × List (Bits.Word × Tally) × List Tally

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifBuffers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling a motif argument from its numerical widths and operand ranges -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP StackInterpreter MotifSelector MotifBlocks MotifConversion
open MotifGrid PairSimulation LocalHistory Carry Staff Strip
open scoped Classical
noncomputable section

theorem bank_poly {I X A : Type} [Fintype I] [Codec X] [Codec A]
    (item : I → X → A) (p : ∀ i, Poly (item i)) : Poly (fun x => bank (fun i => item i x)) := by
  have build (n : ℕ) (f : Fin n → X → A) (cost : ∀ i, Poly (f i)) :
      Poly (fun x => List.ofFn (fun i => f i x)) := by
    induction n with
    | zero => simpa using (Code.Poly.const (X:=X) ([] : List A))
    | succ n ih =>
      simp only [List.ofFn_succ]
      exact ((cost 0).pair (ih _ (fun i => cost i.succ))).compose Easy.cons.poly
  exact build _ _ (fun i => p ((Fintype.equivFin I).symm i))

variable {X k J D E : Type} [Codec X] [Field k] [Fintype J] [Fintype D] [Fintype E] [DecidableEq J]
  {a b : D → J} {P : Supply J E} {p : D → ℚ} {q : E → ℚ} {H H' : ℝ}
  (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
  (party : X → Label J) (demand : D → X → Tally) (payload : E → X → Tally)
  (readD : Bool × D → X × Tally → Bits.Word) (readS : Bool × E → X × Tally → Bits.Word)

def demandBank (j : J) (x : X) := bank fun e : Ends a b j =>
  readD (endId e) (x,demand (endId e).2 x)

end
end OAI.Computability.MultitapeWeakETH.MotifFields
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

def placement : Traversal := ⟨.lit 0,.lit 0,.lit 0,.lit 0,.publicWord 0,.header 58⟩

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

abbrev RefreshQuery := HistorySite × Bits.Word × Bits.Word

attribute [local irreducible] source scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryStageDispatch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selecting a fixed local kernel by its chronological pass ordinal -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression PairSimulation LocalHistory CompressorRecords

def chooseAt {A Y : Type} (fs : List (A → Y)) (fallback : A → Y) (q : Tally × A) :=
  (fs[q.1.length]?.getD fallback) q.2

/-- Each full block runs its shrinking stages in order and then one refresh. -/
def dispatch {A Y : Type} {stages : ℕ} (shrinking : Fin stages → A → Y) (refresh : A → Y) (q : Tally × A) :=
  chooseAt (List.ofFn shrinking) refresh ((Staff.quot (q.1,tally (stages+1))).2,q.2)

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

/-- A packed site in the selected shrinking layout. -/
abbrev Site := (X.Base × BitWord (Shrink.J a)) × BitWord g

end PairSimulation.MapResidentRows

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PacketSpan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bit ranges from an addressable bank of placed packets -/

namespace OAI.Computability.MultitapeWeakETH.NamedPackets

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid TerminalWords CompressorRecords
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open scoped Classical Fin.CommRing
noncomputable section

variable {D : Type} [Codec D] (read : D × Bits.Word → Bool)

def range (q : (D × Bits.Word) × Tally) : Bits.Word :=
  (Iter.lineup q.2).map fun i => read (q.1.1,address (q.1.2,i))

theorem range_poly (hr : Poly read) : Poly (range read) := by
  classical
  by_cases live : Nonempty D
  · have base : Poly (fun q : (D × Bits.Word) × Tally => q.1.2) := by fun_prop
    have one := ((Easy.fst.compose Easy.fst).poly.pair ((base.pair Easy.snd.poly).compose address_poly)).compose hr
    exact (Easy.fst.poly.pair (Easy.snd.poly.compose Iter.poly_line)).compose (Poly.push (live.some,[]) [] one)
  · convert (Code.Poly.const (X:=(D × Bits.Word) × Tally) ([] : Bits.Word)) using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    exact (live ⟨x.1.1⟩).elim

end
end OAI.Computability.MultitapeWeakETH.NamedPackets
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkPreparedCall
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A native map-call descriptor from a selected shrinking term

The real demand and supply readbacks, the recorded branch widths and the
private workspace intervals supply every input of the compiled descriptor
writer. These facts hold for arbitrary choices of the local half-wires and
absorbed words, including data on which the grouped entry test rejects.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkPreparedCall

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData Compression.ShrinkMotif
open MotifGrid MotifBlocks MotifConversion MotifEntry NetworkKernel
open scoped Fin.CommRing

variable {a g b pad w p r k t n limit endAddr : ℕ} {K : Type} [_root_.Field K] {factor : ℝ}
variable (F : FixedBlock K demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (X : State a (packingLaneBits a g))
/-- Classical decidable equality on the compression state’s base vertices for the native
map-call descriptor of a selected shrink term. -/
noncomputable local instance instDecidableEqBase : DecidableEq X.Base := Classical.decEq _
variable (selection : X.ShrinkSelection F) (layout : Bool) (subdiv : Fin 4 → ℕ)
variable {next : Equiv.Perm (X.Base × BitWord (packingTagBits (2 ^ a)))}
variable (I : X.packingData.ShrinkIndex layout subdiv next (2 ^ b) pad) (hpos : ∀ t, 0 < subdiv t)
variable (m : X.packingData.Motif) (j : Fin 6)
/-- Supply widths of a motif for the term chosen by the shrinking selection. -/
noncomputable abbrev width (e : X.packingData.Motif) :=
  X.packingData.shrinkSupplyWidths X.shrinkNumber X.packingWidth F e (selection e)

end PairSimulation.ShrinkPreparedCall

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidentResults
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Acceptance and labels of the ordered list of resident map results -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP Compression Compression.ShrinkMotif PairSimulation
open LocalHistory CompressorRecords MapResidentRows MotifGrid MotifBlocks MotifConversion
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] Compression.PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
attribute [local irreducible] Compression.ShrinkEnergy.chosenLayout ShrinkRole.MapWitness.names ShrinkRole.MapWitness.input

def checked (rows : List (Option (List Tally))) :=
  bif rows.any Option.isNone then none else some ((rows.map (fun x => x.getD [])).flatten)

theorem checked_some (rows : List (Option (List Tally))) (h : (checked rows).isSome = true) :
    checked rows = some ((rows.map (fun x => x.getD [])).flatten) := by
  unfold checked at *
  cases flag : rows.any Option.isNone <;> simp_all

theorem map_default {L : Type} (f : L → Tally) (x : Option (List L)) :
    (x.map (List.map f)).getD [] = (x.getD []).map f := by cases x <;> rfl

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryShrink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running selected shrinking sites against chronological descriptor memory -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression BurstRAM CompressorRecords DescriptorSpace
open PairSimulation LocalHistory TraversalRows TraversalRoles NetworkKernel DyadicBudget ShrinkMap ShrinkRole Filter
open scoped Classical Fin.CommRing
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] Compression.PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
attribute [local irreducible] Compression.ShrinkEnergy.chosenLayout

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

/-- The three transmitted operands are the keyed old packets, the parent packet and
the keyed hidden fields. The other input locates the selected site in the native log. -/
abbrev ShrinkQuery := HistorySite × ((NamedPackets.Bank × Bits.Word) × NamedPackets.Bank)

attribute [local irreducible] source scale executeLevels

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkKernelReader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the private kernel choice of a selected shrinking site -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif PairSimulation LocalHistory
open NetworkKernel CompressorRecords ShrinkMap MotifConversion
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical Fin.CommRing
noncomputable section

abbrev ShrinkReadQuery := (HistorySite × (NamedPackets.Bank × Bits.Word)) × Bits.Word

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LeafSyntax
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the sparse traversal's retained formula into grid input -/

namespace OAI.Computability.MultitapeWeakETH.LeafSyntax

open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open IntegerMultiplication.Code Encoding FormulaRanks
open _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks (cmp)

def clause (bits : Word) : Key :=
  SyntaxSort.arrange Iter.small ((records bits).map ruler)

/-- Both levels of sorting operate on the actual encoded body from the DFS work stack. -/
def body (bits : Word) : List Key :=
  SyntaxSort.arrange (cmp 3) ((records bits).map clause)

/-- Full permutation table compilation starting with the two unary size
fields and the raw clause bytes owned by the leaf. -/
def prepare (b : ℕ) (q : Query) := CNFNetwork.SyntaxProgram.prepare b (q.1,q.2.1,body q.2.2)

end OAI.Computability.MultitapeWeakETH.LeafSyntax
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SourceProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Original factors on the actual sparse traversal and compression tapes -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open IntegerMultiplication Code Carry Staff Strip NearSquareRoot.Benes
open VPVNP Compression PairSimulation PackedSwitches SyntaxProgram DyadicBudget FormulaRanks
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork (stages)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (formulaContext)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (regime)
open scoped Classical
noncomputable section

/-- Prepare both the formula endpoint lists and the switch tables from the retained clause body. -/
def sourceInput (K : ℕ) (q : SourceQuery) : Input :=
  let u := K * index (4*K) q.1.1.length
  let g := 3*u
  let l := u+2
  let cs := LeafSyntax.body q.1.2.2
  let tables := generateTables (tally (g+l),LeafSyntax.prepare (4*K) q.1)
  (context (tally (g+u),q.1.2.1,cs),columnAt (((tally g,tally l),tables),q.2))

def sourceCheck (K : ℕ) (q : SourceQuery) := evaluate (sourceInput K q)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SourceReader
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Zero-bit source readers in the same expansion that counts the DFS leaf -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open IntegerMultiplication Code VPVNP Compression PairSimulation LocalHistory NetworkKernel
open NearSquareRoot.Benes DyadicBudget FactorizedCompression
open _root_.OAI.Computability.MultitapeWeakETH.FactorizedCompression (optionalReader)
open scoped Classical
noncomputable section

/-- An original vertex leaves the unread suffix intact when its factor is one. -/
def sourceRead (K : ℕ) (q : SourceQuery × Bits.Word) : Option Bits.Word :=
  bif sourceCheck K q.1 then some q.2 else none

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Depth-first tape traversal of the placed child packets in a local witness -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code

/-- Chronological layer, site ordinal, and the site's packed half-wire argument. -/
abbrev Job := (Tally × Tally) × Bits.Word
abbrev Store := (List Job × Bits.Word) × List Tally
abbrev Answer := (List Job × Bits.Word) × List Tally
abbrev Visit (D : Type) := (D × Job) × Bits.Word → Option Answer

def first (js : List Job) : Job := List.casesOn js default (fun j _ => j)
def rest (js : List Job) : List Job := List.casesOn js [] (fun _ tail => tail)
def empty (js : List Job) : Bool := List.casesOn js true (fun _ _ => false)

variable {D : Type} (visit : Visit D)

/-- A successful local parser supplies its children in canonical placement order.
The first child runs on the suffix left by its parent. -/
def tick (q : D × Option Store) : Option Store :=
  let st := data? q.2
  let pending := st.1.1
  let answer := visit ((q.1,first pending),st.1.2)
  let a := data? answer
  bif present q.2 then
    bif empty pending then q.2 else
      bif present answer then some ((a.1.1 ++ rest pending,a.1.2),st.2 ++ a.2) else none
  else none

def advance (ctx : D) (s : Option Store) := tick visit (ctx,s)

@[simp] theorem advance_none (ctx : D) : advance visit ctx none = none := rfl

@[simp] theorem advance_done (ctx : D) (tail : Bits.Word) (labels : List Tally) :
    advance visit ctx (some (([],tail),labels)) = some (([],tail),labels) := rfl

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

abbrev Kernel := ShrinkReadQuery → Option (List Tally × Bits.Word)
abbrev NodeQuery := (HistorySite × Bits.Word) × Bits.Word
abbrev VisitContext := LeafSyntax.Query × WriteBytes

/-- Each child inherits the preceding layer and its own ordered packet. -/
def childJobs (q : Tally × (List Tally × List Bits.Word)) : List Job :=
  (zipFair [] [] q.2).map fun p => ((q.1,p.1),p.2)

end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessPushCodes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact witness words for pushing site factors through a compression term -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code VPVNP CompressorRecords NetworkKernel PairSimulation LocalHistory
open scoped Classical
noncomputable section

variable {D : Type} {visit : Visit D} {ctx : D}

variable {R L : Type}
  [CommRing R]
  [Fintype L]
  {f : L → R}
  {N : _root_.OAI.Computability.VPVNP.NetworkKernel.Network}
  {t : Term R N}
  (r : TermParsers f t)
  (P : SiteParsers f N)
  (before : ∀ v, N.Half v → Job)
  (parent : ∀ v, t.output.Half v → Job)

def children (v : t.output.Site) (a : Placed t.place N.Half v) :=
  List.ofFn fun j => let u := (r.order.children v).entries j; before u.val (a u.val u.prop)

end
end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.VPVNP_PairSelectedKernelReaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Identifying the actual local kernel reader at every recorded pass

The origin recorded by the online descriptor selects the very same shrink
or refresh term parser as the repeated monomial history, including its
kernel witnesses and all private choice words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression NetworkKernel CompressorRecords

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
  {a g b n : ℕ} {X : State a g}

/-- Recover the concrete local term parser indicated by the recorded
pass constructor, before any surrounding bind or repeat operation. -/
noncomputable def originReader {p : StatePass R X b n} (origin : PassOrigin B f hf p) :
    ∀ i, TermParsers f (p.step.term i) :=
  match origin with
  | .shrink j h Y => (shrinkPassReaders B f hf j h Y).termParsers
  | .refresh Y => ((refreshProcedureReaders B f hf _ _ rfl Y).1).termParsers

open _root_.OAI.Computability.VPVNP.CompressorRecords (bindOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (idOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.seq)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.reindex)
open _root_.OAI.Computability.VPVNP.CompressorRecords (shrinkOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (refreshOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (prefixOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (blockOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (repeatOrigins)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSelectedPacketOrders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The actual ordered half-wire packet at every selected pass

The next term's numerical slot order agrees with the state's argument
arena, also across the output network identification between two stages.
At the initial cursor site this recovers the four independently supplied
port buffers used by the physical leaf.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TreeDecode

open BurstRAM PrivateRAM DFS NetworkKernel CompressorRecords LocalHistory NodeArguments Compression
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (castParsers)

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {f : L → R}
    {a g a' g' b n : ℕ} {X : State a g}

/-- Pull a site's half-wire encoder back across a network equality so that the output term can
use the next state's packed bits. -/
def pullBits {N Y : Network} (eqn : N = Y) (bits : ∀ v, Y.Half v → List Bool) :
    ∀ v, N.Half v → List Bool := by cases eqn; exact bits

end PairSimulation.TreeDecode

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform space and fuel cutoffs for the private witness traversal -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data?)

structure Meter (A : Type) [Codec A] where
  count : A → Tally
  program : Poly count
  length : ∀ a, (count a).length = size a

def atom {A : Type} [Codec A] (unit : ∀ a : A, size a = 1) : Meter A :=
  ⟨fun _ => [()],Code.Poly.const _,fun a => (unit a).symm⟩

def Meter.pair {A B : Type} [Codec A] [Codec B] (x : Meter A) (y : Meter B) : Meter (A × B) where
  count p := () :: (x.count p.1 ++ y.count p.2)
  program := ((Code.Poly.const ()).pair ((Easy.fst.poly.compose x.program).app (Easy.snd.poly.compose y.program))).compose Easy.cons.poly
  length p := by simp [x.length,y.length]

def Meter.list {A : Type} [Codec A] (x : Meter A) : Meter (List A) where
  count xs := () :: (xs.map (fun a => () :: x.count a)).flatten
  program := ((Code.Poly.const ()).pair ((Poly.maps _ (((Code.Poly.const ()).pair x.program).compose Easy.cons.poly)).compose Easy.flatten.poly)).compose Easy.cons.poly
  length xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.map_cons,List.flatten_cons,List.length_cons,List.length_append,size_cons,x.length] at *
      omega

def stored : Meter Store :=
  let t := (atom (A:=Unit) (fun _ => rfl)).list
  let word := (atom size_bit).list
  (((t.pair t).pair word).list.pair word).pair t.list

def fits (q : Tally × Tally) := (cutLists q).2.isEmpty

/-- Retain a candidate traversal state only within its unary space budget. -/
def clip (q : Tally × Option Store) : Option Store :=
  bif fits (q.1,stored.count (data? q.2)) then q.2 else none

variable {D : Type} [Codec D] (visit : Visit D)

abbrev ClockState (D : Type) := (D × Tally) × Option Store

def clockStep (p : ClockState D) : ClockState D :=
  (p.1,clip (p.1.2,tick visit (p.1.1,p.2)))

def clockRun (p : Tally × ClockState D) := (clockStep visit)^[p.1.length] p.2

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkResult
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Acceptance of the polynomially clocked witness traversal -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data?)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (present)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (empty)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (fits)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (stored)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (Meter.count)

variable {D : Type} (visit : Visit D) (ctx : D) (cap : Tally)

/-- Read a completed forest; each unfinished frontier and each failed parse rejects. -/
def finish (q : Option Store) : Option (Bits.Word × List Tally) :=
  let st := data? q
  bif present q then bif empty st.1.1 then some (st.1.2,st.2) else none else none

/-- Physical decoder for a forest with independently supplied unary time and space budgets. -/
def evaluate [Codec D] (q : Tally × ClockState D) := finish (clockRun visit q).2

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

abbrev SiteJobs (N : _root_.OAI.Computability.VPVNP.NetworkKernel.Network) := ∀ u, N.Half u → Job

def NodeSpec {t : Term R N} (r : TermParsers f t) (before : SiteJobs N) (after : SiteJobs t.output) : Prop :=
  ∀ u new, ∃ names : ∀ old, (r.witness u old new).Choice → List (Fin hist),
    (∀ old x l, (names old x).count (order l) = (r.witness u old new).exponents x l) ∧
    ∀ bits jobs tail labels, visit ((ctx,after u new),bits) = some ((jobs,tail),labels) ↔
      ∃ old x, jobs = children r before u old ∧ bits = r.nodeBits u old new x ++ tail ∧
        labels = (names old x).map (tally ∘ Fin.val)

end
end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryKernelSpec
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Private words and global exponents of the two scheduled kernel readers -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif CompressorRecords NetworkKernel
open Compression.DegreeRefresh Compression.Refresh PairSimulation LocalHistory PortRefresh
open ShrinkMap
open scoped Classical Fin.CommRing
noncomputable section

/-- One fixed list of global coefficient ordinals per local choice. The reader
consumes its scheduled code and returns the exact remaining private suffix. -/
def KernelSpec {L X : Type} {hist : ℕ} (order : L ≃ Fin hist) (encode : X → Bits.Word)
    (exponents : X → L → ℕ) (run : Bits.Word → Option (List Tally × Bits.Word)) : Prop :=
  ∃ names : X → List (Fin hist), (∀ x l, (names x).count (order l) = exponents x l) ∧
    ∀ bits labels tail, run bits = some (labels,tail) ↔
      ∃ x, bits = encode x ++ tail ∧ labels = (names x).map (tally ∘ Fin.val)

set_option allowUnsafeReducibility true in
attribute [local reducible] PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
attribute [local irreducible] ShrinkEnergy.chosenLayout
set_option quotPrecheck false in
local notation "scheduled" => (shrinkPassReaders B f hf i rfl z.state).termParsers z.choice

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryEvaluator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing the full private site reader on bit tapes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NodeArguments WitnessWalk DyadicBudget NetworkKernel
open scoped Classical
noncomputable section

abbrev PrivateQuery := (VisitContext × Job) × Bits.Word

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IntegralInstructions
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time signed-word programs for arithmetic in a fixed integral basis -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code Bits Grid
open scoped Classical
noncomputable section

def literal (z : ℤ) : S := (decide (z<0),phrase (z.natAbs+1) z.natAbs)

def wordAt : ℕ → List S → S
  | 0, ws => List.casesOn ws (literal 0) (fun x _ => x)
  | i+1, ws => wordAt i (List.casesOn ws [] (fun _ tail => tail))

/-- The native tree codec carries a finite list of signed binary words.
A fixed basis determines the number and order of coordinates. -/
def decodeCoordinates {R : Type} [CommRing R] {m : ℕ} (basis : Module.Basis (Fin m) ℤ R) (ws : List S) : R :=
  ∑ i : Fin m, whole (wordAt i.val ws) • basis i

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IntegralResidues
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded-word evaluation of an integral-basis arithmetic expression -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code Bits Grid
open _root_.OAI.Computability.MultitapeWeakETH.TemplateArithmetic (wordAt)
open scoped Classical
noncomputable section

/-- The output always occupies m signed coordinates of exactly w magnitude bits. -/
def FitsWidth (m w : ℕ) (ws : List S) := ws.length = m ∧ ∀ a ∈ ws, a.2.length = w

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_StreamExpansion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact enumeration with separate outer and local Boolean loops -/

namespace OAI.Computability.MultitapeWeakETH.FactorizedCompression

open VPVNP Compression NetworkKernel PairSimulation.LocalHistory ReaderEnumeration Finset
open scoped Classical
noncomputable section

variable {k R : Type} [Field k] [Field R] {S : BlockSchedule k} (B : S.Templates) (f : B.Entry → R)
    (hf : B.IsSolution f) {g : ℕ} (T : ℕ) (h : T*S.laneBits ≤ g) (X : State (S.degreeExponent 0) g)

/-- A fixed-length deterministic search evaluates a local factor over its
monomial codes. Every rejected candidate contributes zero. -/
def localSum {I : Type} [Fintype I] {f : I → R} {N : _root_.OAI.Computability.VPVNP.NetworkKernel.Network}
    (Q : SiteParsers f N) (L : ℕ) (v : N.Site) (b : N.Half v) :=
  let W := Q.witnesses v b
  treeSum (fun bits => (decode (Q.read v b) bits).elim 0 (fun c => Diagonal.labelMonomial f (W.exponents c))) L []

end
end OAI.Computability.MultitapeWeakETH.FactorizedCompression
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IntegralStream
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact streamed accumulation in the fixed ring of integers -/

namespace OAI.Computability.MultitapeWeakETH.FactorizedCompression

open VPVNP Compression PairSimulation.LocalHistory NetworkKernel ReaderEnumeration TemplateArithmetic
open scoped NumberField Classical BigOperators
noncomputable section

variable {I K : Type} [Fintype I] [Field K] [NumberField K] (f : I → K) (d : ℤ)
    (integral : ∀ i, IsIntegral ℤ ((d:K)*f i))

def integralLocal {N : _root_.OAI.Computability.VPVNP.NetworkKernel.Network} (Q : SiteParsers f N) (L M : ℕ) (v : N.Site) (a : N.Half v) : 𝓞 K :=
  treeSum (fun w => (decode (Q.read v a) w).elim 0 fun c =>
    scaledTerm f d integral M ((Q.witnesses v a).exponents c)) L []

end
end OAI.Computability.MultitapeWeakETH.FactorizedCompression
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidueFold
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite sums and products of bounded integral-basis representatives -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code Bits Grid
open _root_.OAI.Computability.MultitapeWeakETH.TemplateArithmetic (literal)
open scoped Classical
noncomputable section

abbrev Rep := List S
variable {R : Type} [CommRing R] {m : ℕ} (basis : Module.Basis (Fin m) ℤ R)

def residue (w : ℕ) (a : Rep) : Mod R w := Ideal.Quotient.mk _ (decodeCoordinates basis a)

def constant (x : R) : Rep := List.ofFn fun i : Fin m => literal (basis.repr x i)

abbrev Combine := Tally × (Rep × Rep) → Rep

def foldRep (op : Combine) (q : (Tally × Rep) × List Rep) : Rep :=
  q.2.foldl (fun a x => op (q.1.1,a,x)) q.1.2

structure ResidueOps (basis : Module.Basis (Fin m) ℤ R) where
  add : Combine
  mul : Combine
  add_cost : Poly add
  mul_cost : Poly mul
  add_fit : ∀ w a b, FitsWidth m w (add (tally w,a,b))
  mul_fit : ∀ w a b, FitsWidth m w (mul (tally w,a,b))
  add_eq : ∀ w a b, residue basis w (add (tally w,a,b)) = residue basis w a + residue basis w b
  mul_eq : ∀ w a b, residue basis w (mul (tally w,a,b)) = residue basis w a * residue basis w b

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SearchWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the exact real-power cutoff by integer comparisons -/

namespace OAI.Computability.MultitapeWeakETH.DyadicBudget

open IntegerMultiplication Code Strip Staff Carry

/-- Decide whether the positive candidate index belongs to the search prefix. -/
def test (d : ℕ) (q : Tally × Tally) := decide ((q.2.length+1)^d ≤ q.1.length^(d-1))

def searchWidth (d : ℕ) (q : Tally) :=
  ruler (((Iter.lineup q).map (fun j => test d (q,j))).filter id)

end OAI.Computability.MultitapeWeakETH.DyadicBudget
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PaddedSearch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing all fixed-length searches in polynomial time in the candidate pool size -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code VPVNP ReaderEnumeration Strip Staff Carry
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (allFields)
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {m : ℕ} {basis : Module.Basis (Fin m) ℤ R} (ops : ResidueOps basis)

def sumReps (q : Tally × List Rep) := foldRep ops.add ((q.1,constant basis 0),q.2)
def prodReps (q : Tally × List Rep) := foldRep ops.mul ((q.1,constant basis 1),q.2)

/-- Capping the request by the supplied space hint keeps even malformed
inputs within the polynomial running time of the tape program. -/
def candidates (q : Tally × Tally) : List Bits.Word := allFields q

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

abbrev LocalArgs (X : Type) := (Tally × Tally) × X
abbrev LocalSumQuery (X : Type) := LocalArgs X × List Bits.Word

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PrivateCandidate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a terminal factor from a shared assignment and a padded private word -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NodeArguments WitnessWalk DyadicBudget NetworkKernel TerminalWords
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (zeros)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical
noncomputable section

abbrev SiteQuery := (LeafSyntax.Query × SharedData) × Tally
abbrev FactorQuery := SiteQuery × Bits.Word

def padding (a : Bits.Word × List Tally) := bif zeros a.1 then some a.2 else none

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidueSweep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete tape evaluation of a sparse formula with an explicit candidate pool -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP PairSimulation LocalHistory TerminalWords
open TemplateArithmetic ReaderEnumeration
open scoped Classical
noncomputable section

/-- The parameters contain the encoded formula, common modulus width,
private search depth, terminal site ordinals and the binary candidate pool. -/
abbrev Sweep := (LeafSyntax.Query × (Tally × Tally)) × (List Tally × List Bits.Word)

namespace Sweep

abbrev formula (q : Sweep) := q.1.1
abbrev width (q : Sweep) := q.1.2.1
abbrev budget (q : Sweep) := q.1.2.2
abbrev sites (q : Sweep) := q.2.1
abbrev pool (q : Sweep) := q.2.2

variable {R : Type} [CommRing R] {m : ℕ} {basis : Module.Basis (Fin m) ℤ R} (ops : ResidueOps basis)
    (factor : LocalSumQuery SiteQuery → Rep) (shared : SharedQuery → Option SharedData)

def vertex (x : (Sweep × SharedData) × Tally) :=
  factor ((x.1.1.1.2,(x.1.1.formula,x.1.2),x.2),x.1.1.pool)

def wires (q : Sweep × SharedData) := prodReps ops (q.1.width,q.1.sites.map (fun i => vertex factor (q,i)))

def term (q : (Sweep × Bits.Word) × Bits.Word) :=
  (shared ((q.1.1.formula.1,q.1.2),q.2)).elim (constant basis 0) fun data => wires ops factor (q.1.1,data)

def inner (q : Sweep × Bits.Word) :=
  sumReps ops (q.1.width,q.1.pool.map (fun b => term ops factor shared (q,b)))

def total (q : Sweep) :=
  sumReps ops (q.width,q.pool.map (fun a => inner ops factor shared (q,a)))

end Sweep
end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseLeafProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the exact sparse count on a tape with an explicit search allowance -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Strip Staff Carry VPVNP Compression DyadicBudget TemplateArithmetic
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement Filter
open scoped Classical NumberField
noncomputable section

abbrev CountQuery := LeafSyntax.Query × Tally

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end


