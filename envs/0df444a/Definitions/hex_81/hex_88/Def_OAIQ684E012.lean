-- Prove2me | Definitions.hex_81.hex_88.Def_OAIQ684E012
-- name    : OAIQ684E012
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:23:05.97493+00:00
-- url     : https://prove2.me/theorems/8188c4ac-b975-56a6-b8bf-2ca8ec21d951
-- title:
--   Definitions bundle OAIQ684E012 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 202 declarations of OpenAI's Lean: 149 definitions, 30 inductive types or structures, 2 instances and 21 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck.query`, `OAI.Computability.MultitapeWeakETH.CallProgram.RowInput`, `OAI.Computability.MultitapeWeakETH.CallProgram.output`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.KernelDegrees`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan.reg`, `OAI.Computability.MultitapeWeakETH.NativeGrid.Q`, `OAI.Computability.MultitapeWeakETH.NativeGrid.leafReg`, `OAI.Computability.MultitapeWeakETH.NativeGrid.pullJob`, `OAI.Computability.MultitapeWeakETH.NativeGrid.reg`, `OAI.Computability.MultitapeWeakETH.NativeGrid.regime`, `OAI.Computability.MultitapeWeakETH.NativeGrid.volumeReg`, `OAI.Computability.MultitapeWeakETH.PackedSwitches.rootProduct`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.readBack`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.seed`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.selectFuelAt`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.selected`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.FoldState`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.clipAll`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.foldStep`, `OAI.Computability.MultitapeWeakETH.WitnessWalk.limited`, `OAI.Computability.VPVNP.CompressorRecords.BaseOutput.writeBase`, `OAI.Computability.VPVNP.CompressorRecords.BlockHeadReads.Inputs`, `OAI.Computability.VPVNP.CompressorRecords.BlockHeadStability.Inputs`, `OAI.Computability.VPVNP.CompressorRecords.BlockHeadStability.same`, `OAI.Computability.VPVNP.CompressorRecords.BundleRAM.store`, `OAI.Computability.VPVNP.CompressorRecords.BundleWidthScatter.offset`, `OAI.Computability.VPVNP.CompressorRecords.CanonicalWorker.connected`, `OAI.Computability.VPVNP.CompressorRecords.FlatRows.loadList`, `OAI.Computability.VPVNP.CompressorRecords.Greedy.AccessRun`, `OAI.Computability.VPVNP.CompressorRecords.Greedy.Run`, `OAI.Computability.VPVNP.CompressorRecords.OrderMatches`, `OAI.Computability.VPVNP.CompressorRecords.PassTimeline.blockStart`, `OAI.Computability.VPVNP.CompressorRecords.PassTimeline.shrinkPrefix`, `OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe.readCount`, `OAI.Computability.VPVNP.CompressorRecords.PortRankRAM.preEvents`, `OAI.Computability.VPVNP.CompressorRecords.PortRankRAM.walkEvents`, `OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan.halfSlot`, `OAI.Computability.VPVNP.CompressorRecords.PortRefresh.ExpanderROM.address`, `OAI.Computability.VPVNP.CompressorRecords.PortRefresh.ExpanderROM.value`, `OAI.Computability.VPVNP.CompressorRecords.PortRefresh.IncidenceWorkerSafety.readPart` and 139 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_ChainClock`, `MultitapeWeakETH_ChildScan`, `MultitapeWeakETH_HistoryEvaluator`, `MultitapeWeakETH_HistoryForest`, `MultitapeWeakETH_HistoryOperand`, `MultitapeWeakETH_HistoryRefreshQuery`, `MultitapeWeakETH_IntegralResidues`, `MultitapeWeakETH_LaneValidator`, `MultitapeWeakETH_LocalDegrees`, `MultitapeWeakETH_ReplayProgram`, `MultitapeWeakETH_ResidueFold`, `MultitapeWeakETH_SparseLeafProgram`, `MultitapeWeakETH_SparseNode`, `MultitapeWeakETH_SparsePreparation`, `MultitapeWeakETH_SwitchContraction`, `MultitapeWeakETH_WitnessWalkResult`, `VPVNP_CompressorBlockHeadReads`, `VPVNP_CompressorBlockHeadStability`, `VPVNP_CompressorBlockHeadWindows`, `VPVNP_CompressorCanonicalNativeTapes`, `VPVNP_CompressorCompleteShrinkRates`, `VPVNP_CompressorFlatRowOperands`, `VPVNP_CompressorGreedyVisitAccess`, `VPVNP_CompressorLevelOrder`, `VPVNP_CompressorPassTimeline`, `VPVNP_CompressorRecordGreedy`, `VPVNP_CompressorRecordRefreshBaseOutput`, `VPVNP_CompressorRecordRefreshDemandScan`, `VPVNP_CompressorRecordRefreshExpanderROM`, `VPVNP_CompressorRecordTermScores`, `VPVNP_CompressorRecordsBundleScan`, `VPVNP_CompressorRecordsBundleWidthScatter`, `VPVNP_CompressorRecordsOnlineRun`, `VPVNP_CompressorRecordsPhaseRecipe`, `VPVNP_CompressorRecordsPortRankRAM`, `VPVNP_CompressorRecordsShrinkOutputBuild`, `VPVNP_CompressorRecordsShrinkPreimages`, `VPVNP_CompressorRecordsShrinkScan`, `VPVNP_CompressorRecordsShrinkWords`, `VPVNP_CompressorRefreshIncidenceWorkerSafety`, `VPVNP_CompressorRefreshMapOperands`, `VPVNP_CompressorRefreshPlacementPacket`, `VPVNP_CompressorRefreshPlacementResults`, `VPVNP_CompressorRefreshPrepareGroup`, `VPVNP_CompressorRefreshSelectorInput`, `VPVNP_CompressorRefreshSelectorLogs`, `VPVNP_CompressorRefreshWindowRun`, `VPVNP_CompressorResidentGeometry`, `VPVNP_CompressorResidentNativeWalk`, `VPVNP_CompressorResidentPhysicalFrame`, `VPVNP_CompressorScheduledSliceRates`, `VPVNP_CompressorScriptWindow`, `VPVNP_CompressorSelectedDirectoryHistory`, `VPVNP_CompressorSelectedPayloadFrames`, `VPVNP_CompressorShrinkABSliceFootprint`, `VPVNP_CompressorShrinkABSliceReads`, `VPVNP_CompressorShrinkABSliceRecipe`, `VPVNP_CompressorShrinkABSliceVisits`, `VPVNP_CompressorShrinkAllocatedTables`, `VPVNP_CompressorShrinkBlockInputs`, `VPVNP_CompressorShrinkBundlePlan`, `VPVNP_CompressorShrinkBundleWalk`, `VPVNP_CompressorShrinkDemandGather`, `VPVNP_CompressorShrinkDemandGatherCall`, `VPVNP_CompressorShrinkOutputCharges`, `VPVNP_CompressorShrinkPrefixCharge`, `VPVNP_CompressorShrinkPublishedHeader`, `VPVNP_CompressorShrinkResidentDirectory`, `VPVNP_CompressorShrinkResidentFootprint`, `VPVNP_CompressorShrinkResidentPackets`, `VPVNP_CompressorShrinkScheduledCharges`, `VPVNP_CompressorShrinkScoreVisits`, `VPVNP_CompressorShrinkScoreWalk`, `VPVNP_CompressorShrinkSelectedTailPackets`, `VPVNP_CompressorShrinkSlotBoundary`, `VPVNP_CompressorShrinkSlotLaunch`, `VPVNP_CompressorShrinkSlotOperandFootprint`, `VPVNP_CompressorShrinkSlotPackets`, `VPVNP_CompressorShrinkSlotWindow`, `VPVNP_CompressorShrinkSurvivingPackets`, `VPVNP_CompressorShrinkTablesPhysical`, `VPVNP_CompressorShrinkTermOnline`, `VPVNP_CompressorShrinkTermPackets`, `VPVNP_CompressorShrinkTermSelection`, `VPVNP_CompressorShrinkWidthFootprints`, `VPVNP_CompressorSlotBaseLookup`, `VPVNP_CompressorSlotOwnerAgreement`, `VPVNP_CompressorSlotOwnerDecode`, `VPVNP_CompressorSlotWidth`, `VPVNP_CompressorSourceOnline`, `VPVNP_CompressorSurvivingCells`, `VPVNP_CompressorSurvivingGeometry`, `VPVNP_CompressorSurvivingImage`, `VPVNP_CompressorSurvivingNative`, `VPVNP_CompressorSurvivingPass`, `VPVNP_CompressorSurvivingVisit`, `VPVNP_CompressorTermRowStart`, `VPVNP_CompressorTermWorkerDispatch`, `VPVNP_CompressorTermWorkerRun`, `VPVNP_CompressorWorkspaceIntervals`, `VPVNP_PairNodeChildPackets`, `VPVNP_PairRefreshHalfDecoder`, `VPVNP_PairRefreshTraversalValue`, `VPVNP_PairSelectedKernelReaders`, `VPVNP_PairShrinkRoleHandoff`, `VPVNP_PairSimulationAssemblyBounds`, `VPVNP_PairSimulationHistoryBounds`, `VPVNP_PairSimulationScanTrace`, `VPVNP_PairSimulationSelectorBounds`, `VPVNP_PairSimulationSelectorRow`, `VPVNP_PairSimulationSelectorStart`, `VPVNP_PairSimulationWorkerRebase`, `VPVNP_PairTerminalGatherGeometry`, `VPVNP_PairTraversalRows`, `VPVNP_PairTraversalSelectedOrder`, `VPVNP_PairTypedVertexJobs`, `VPVNP_RAMTapePublicGeometryPorts`, `VPVNP_RAMTapeSiteProcessorPorts`.
--
--   **Imports.** It imports the published bundle `Def_SubexponentialSAT`; the bundles `OAIQ684E005`, `OAIQ684E006`, `OAIQ684E007` and `OAIQ684E008` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E016` and `OAIQ684E035`; the statements `OAI.Computability.MultitapeWeakETH.DyadicBudget.enumeration_bits`, `OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration`, `OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_branches`, `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.ab_run`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledRates.scheduledABCounts`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.guarded_walk`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.walk_unique`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.absolute_address`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.absolute_input` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.role_address`; the proofs of `OAI.Computability.MultitapeWeakETH.DyadicBudget.enumeration_bits`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.selected_degree`, `OAI.Computability.MultitapeWeakETH.NativeGrid.Sweep.total_poly`, `OAI.Computability.MultitapeWeakETH.NativeGrid.factorEval_poly`, `OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration`, `OAI.Computability.MultitapeWeakETH.NativeGrid.resident_node`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.residue_ops`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.sumLocal_poly`, `OAI.Computability.MultitapeWeakETH.variable_count_decision`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.header_walk`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.absolute_address`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.absolute_input`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.role_address` and `OAI.Computability.VPVNP.PairSimulation.LocalHistory.selectedSite_length_le`.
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
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchContraction
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def rootProduct (f : Validator g l R) (z : Payloads stages a g l) :=
  ∏ v : BitWord g, f v (emit stages t ha (0,v) (shared stages z (0,v)))
    (receive stages t ha (0,v) (shared stages z (0,v)))

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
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

abbrev Run (state : Word w) (m : Memory w) (code : Code)
    (rs out : Regs w 8) (steps probes : ℕ) :=
  ∃ es, trace (Fin.elim0) state code rs m = some (es, out, m) ∧
    es.length = steps ∧ countProbes es = probes

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The scan needs distinct output cells and persistent access to the old
columns. Different input lookups may freely share an address. -/
structure Regions (p : Fin 14 → Word w) (N : ℕ) : Prop where
  fits : N ≤ 2 ^ w
  unique : ∀ (t u : Fin 4) (i j : Word w), i.val < N → j.val < N →
    (outAddr p t i = outAddr p u j ↔ t = u ∧ i = j)
  inputs : ∀ (c t : Fin 4) (i j : Word w), i.val < N → j.val < N →
    readAddr p c i ≠ outAddr p t j

/-- The returned registers, external work and complete memory contents of a
shrinking scan, including the untouched portion of each output column. -/
structure ScanResult (p : Fin 14 → Word w) (N k n : ℕ) (m : Memory w) (rs : List (Report w)) : Prop where
  endCursor : endState (some (Fin.ofNat _ k)) rs = some (Fin.ofNat _ (k+n))
  calls : rs.length = n
  work : ∀ r ∈ rs, r.events.length = 64 ∧ countProbes r.events = 8
  cost : RAMBuckets.cost (fun r : Report w ↦ countProbes r.events) rs = 9*n
  readback : ∀ (t : Fin 4) (i : Word w), k ≤ i.val → i.val < k+n →
    after m (eventLog rs) (outAddr p t i) = (outputs p m i).field t
  preserve : ∀ addr, (∀ (t : Fin 4) (i : Word w), k ≤ i.val → i.val < k+n → addr ≠ outAddr p t i) →
    after m (eventLog rs) addr = m addr
  inputs : ∀ (c : Fin 4) (i : Word w), i.val < N →
    after m (eventLog rs) (readAddr p c i) = m (readAddr p c i)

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

/-- Read the natural value in a column at the given index, adding the index to its public base
address in word arithmetic. -/
def column (p : Fin 14 → Word w) (m : Memory w) (c : Fin 14) (index : ℕ) : ℕ :=
  (m (p c + word w index).val).val

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPhaseRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def readCount (ls : List (Assign r 5)) := (ls.map fun a ↦ a.rhs.reads).sum

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationHistoryBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The bits consumed at the node, before it expands any children. -/
noncomputable def TermParsers.ownBits {t : Term A N} (r : TermParsers κ t)
    (v : t.output.Site) (a : Placed t.place N.Half v) (z : t.output.Half v) (p : (r.witness v a z).Choice) :=
  (∑ u : t.Preimage v, ((half N u.val (r.order.outgoing u.val) (r.order.incoming u.val) r.payload).encode
    (a u.val u.prop)).length) + ((r.read v a z).encode p).length

/-- The descriptor's fields cover the old halves and locally summed indices.
A field used by several maps can appear once on the left-hand side. -/
def TermParsers.Covered {t : Term A N} (r : TermParsers κ t) (rec : t.output.Site → SiteRecords) : Prop :=
  ∀ v a z p, r.ownBits v a z p ≤ ∑ f, (rec v).width f

/-- At every term and output site, the bits for the old halves and the local kernel choice fit
within the sum of that site's recorded field widths. -/
def Covered {N Y : Network} (c : TermChain A N Y) (r : ChainParsers κ c) : Prop :=
  match c with
  | .done _ => True
  | .more _ rec tail => r.1.Covered rec ∧ Covered tail r.2

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationSelectorBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary size of the descriptor scans

At a shrinking level the motifs are a subset of the old actual arcs. At
a refresh level there is one motif per port block. Each consumes a fixed
number of checked coordinates whose bit length is logarithmic in the
largest incoming width. The estimates here sum the concrete selector
stream and the old site and slot lists along the actual execution branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords NetworkKernel
open scoped Classical

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

/-- Extract the term-selector reader at each pass of an execution, following its selected
continuation to form the reader for a whole descriptor path. -/
def outerReaders {a g b n : ℕ} {X : State a g} :
    (E : StateExecution R b n X) → (W : E.MapWitnesses κ) → ExecutionReaders E W → ChoiceReader.passReaders E
  | .done _, _, _ => ()
  | .more _ tail, W, r => ⟨r.1.select, fun i => outerReaders (tail i) (W.2 i) (r.2 i)⟩

variable {a b l d K : ℕ} {μ : ℝ}

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

variable {k : Type*} [Field k] (S : BlockSchedule k)


section Concrete

open MotifGrid MotifBlocks MotifConversion MotifSelector ShrinkMotif Refresh DegreeRefresh

variable {S} (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)

/-- The descriptor phase reads exactly the admitted sequence of term
choices of the original repeated execution. -/
noncomputable def executeOuterReader {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n) (X : State (S.degreeExponent 0) n) :
    ChoiceReader (B.execute f hf T h X).Choices :=
  ChoiceReader.execution _ (outerReaders _ _ (repeatReaders (blockReaders B f hf) _ T n (Nat.add_sub_of_le h).symm X))

end Concrete
end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerDecode
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Look up the original absolute old arc at the two decoded digits. -/
def digitArc (x : GenuineDigits N J nL d c subdiv) : Arc V H Tag L d c :=
  (oldArcIndex P vertices tags lanes).symm (finProdFinEquiv (x.1.1.2, x.2))

def encodeIdDigits (i : Id P.Motif subdiv) : GenuineDigits N J nL d c subdiv :=
  let p := finProdFinEquiv.symm (oldArcIndex P vertices tags lanes i.2.1.1)
  let bound := Finset.single_le_sum (fun t _ ↦ Nat.zero_le (subdiv t)) (Finset.mem_univ i.1)
  (((i.1, p.1), i.2.2.castLE bound), p.2)

/-- Read the source site and the local dummy number from the address offset
past the genuine interval. The site number is the quotient by the padding
degree and the dummy number is the remainder. -/
def dummySourceSite (a : Fin ((N * (J * nL)) * pad)) : Site V Tag L :=
  (SlotSchedule.siteIndex vertices tags lanes).symm a.divNat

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

/-- The dummy site table stores the tag successor with the same vertex and lane. -/
structure DummyTables (pad : ℕ) (p : Fin 3 → Word w) (m : Memory w) : Prop where
  twoFits : 2 < 2^w
  padCount : (p 0).val = pad
  nextFits : (p 1).val + N*(J*nL) ≤ 2^w
  nextSite : ∀ b : Fin (N*(J*nL)), let site := siteIndex vertices tags lanes
    (m ((p 1).val+b.val)).val = (site (dummyEnd tags true (site.symm b))).val

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTermScores
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Address of the repetition-count word in motif term row `i`. -/
def repetitions (L : Tables w) (i : Word w) := rowBase L i + 1
/-- Address of the axis's payload-width coordinate in the specified motif term row. -/
def payload (L : Tables w) (A : Axis w) (i : Word w) := rowBase L i + 2 + A.coordinate
/-- Select the score-counter address for the Boolean layout side. -/
def counter (L : Tables w) (l : Bool) := L.scoreBase + word l.toNat

/-- Natural supply width of one axis and motif, including the selector width for each stored
repetition. -/
def supplyWidth (L : Tables w) (A : Axis w) (m : Memory w) (i : ℕ) : ℕ :=
  (m (payload L A (word i)).val).val + (m (repetitions L (word i)).val).val * L.selectorBits.val

/-- Sum the axis's weighted squared supply widths over the first `n` motif rows. -/
def axisTotal (L : Tables w) (m : Memory w) (n : ℕ) (A : Axis w) : ℕ :=
  ∑ i ∈ Finset.range n, A.weight.val * supplyWidth L A m i ^ 2

/-- Add the axis totals assigned to the requested layout side. -/
def total (L : Tables w) (m : Memory w) (n : ℕ) (axes : List (Axis w)) (l : Bool) : ℕ :=
  (axes.map (fun A => if A.side = l then axisTotal L m n A else 0)).sum

/-- The updated machine-word score after adding the current row's weighted squared supply width
to its side's counter. -/
def nextScore (L : Tables w) (A : Axis w) (m : Memory w) (i : Word w) : Word w :=
  let width := m (payload L A i).val + m (repetitions L i).val * L.selectorBits
  m (counter L A.side).val + A.weight * (width * width)

/-- The report of one score update, with reads of the repetition count, payload width, and
counter, followed by the counter write and next row cursor. -/
def workerReport (L : Tables w) (A : Axis w) (m : Memory w) (i : Word w) : Report w :=
  let u := repetitions L i
  let v := payload L A i
  let cell := counter L A.side
  ⟨List.replicate 7 .tick ++ [.read u (m u.val)] ++ List.replicate 6 .tick ++ [.read v (m v.val)]
    ++ List.replicate 7 .tick ++ [.read cell (m cell.val), .tick, .write cell (nextScore L A m i), .tick],
    some (i+1)⟩

/-- Only the two accumulator addresses and the output cell need separation. Repetition
and coordinate reads may be shared between axes or between rows. -/
structure Layout (L : Tables w) (n : ℕ) (axes : List (Axis w)) : Prop where
  distinct : Function.Injective (counter L)
  output : ∀ l, L.levelCell ≠ counter L l
  rep : ∀ i < n, ∀ l, repetitions L (word i) ≠ counter L l
  coord : ∀ A ∈ axes, ∀ i < n, ∀ l, payload L A (word i) ≠ counter L l

/-- The words in the counters are residues of the integer totals. All other words still
have their values from the entry to the score phase. -/
structure Snapshot (L : Tables w) (initial current : Memory w) (score : Bool → ℕ) : Prop where
  stored : ∀ l, current (counter L l).val = word (score l)
  frame : ∀ j, (∀ l, j ≠ (counter L l).val) → current j = initial j

/-- The six-event report that writes zero to both score counters and returns zero. -/
def clearReport (L : Tables w) : Report w :=
  ⟨[.tick,.tick,.write L.scoreBase 0,.tick,.tick,.write (L.scoreBase+1) 0],some 0⟩

/-- Choose layout one exactly when its score is strictly smaller than layout zero's score,
resolving ties in favor of zero. -/
def bit (L : Tables w) (m : Memory w) : Word w :=
  if m (L.scoreBase+1).val < m L.scoreBase.val then 1 else 0

/-- The comparison report reads both scores, writes the chosen bit to the level cell, and
returns that bit. -/
def compareReport (L : Tables w) (m : Memory w) : Report w :=
  ⟨[.tick,.read L.scoreBase (m L.scoreBase.val),.tick,.tick,
    .read (L.scoreBase+1) (m (L.scoreBase+1).val),.tick,.tick,.tick,
    .write L.levelCell (bit L m)],some (bit L m)⟩

end CompressorRecords.TermScores

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBaseLookup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting the base target and lane displacement from the endpoint arrays

The packed graph is a lift. At source lane zero the destination lane is the
base arc displacement. Unpacking the destination rectangular slot therefore
recovers both base-table words needed by the next substep, for real and dummy
arcs alike.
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

/-- The actual arc at a given source-role lane over the padded base ID. -/
def atLane (layout : Bool) (z : PaddedId (V × Tag) (Id P.BaseMotif subdiv) pad) (g : L) :
    ActualId P subdiv pad :=
  match z with
  | .inl a => .inl ((P.survivingLaneEquiv layout subdiv).symm (a,g))
  | .inr (b,j) => .inr ((b.1,b.2,g),j)

end CompressorRecords.SlotSchedule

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

/-- Every term of every reachable pass has enough recorded field width at each output site to
cover the bits for its children's old halves and its local kernel choice. -/
def ExecutionCovered {a g b n : ℕ} {X : State a g} :
    (E : StateExecution R b n X) → (W : E.MapWitnesses κ) → ExecutionReaders E W → E.Records → Prop
  | .done _, _, _, _ => True
  | .more _ tail, W, r, rec =>
    (∀ i, (r.1.termParsers i).Covered (rec.1 i)) ∧
      ∀ i, ExecutionCovered (tail i) (W.2 i) (r.2 i) (rec.2 i)

variable {a b l d C m : ℕ} {μ : ℝ}

/-- Coverage of a procedure on every legal input state and lane count. Each branch of the
resulting execution is checked against the records supplied by the procedure's record
bounds. -/
abbrev ProcedureCovered {P : Procedure R a b l d μ} {W : P.MapWitnesses κ}
    (r : ProcedureReaders P W) (B : P.RecordBounds C m) :=
  ∀ g n h X, ExecutionCovered (P.run g n h X) _ (r g n h X) (B.records g n h X)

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
-- module Solutions.OAIQ684.VPVNP_PairTraversalRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Storing placement-fiber rows for the depth-first traversal

In Section 13 and Appendix E of *VP and VNP differ over every field*, each
position has a bounded row listing its immediate old positions. Here the
first two words of a row store its child-list address and count. The remaining
cells hold the actual older descriptor addresses in the reader's order.
Successive layers occupy disjoint intervals, and every row fits in the same
fixed stride, regardless of the wire widths or the chosen branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel Compression

variable {R : Type*}

/-- Site numbers at each stage come from that state's base and lane coordinates. -/
noncomputable def branchOrders [CommSemiring R] {a g b n : ℕ} {X : State a g}
    (E : StateExecution R b n X) (data : E.Records) (z : E.Choices) :
    ChainOrders (E.termChain data z) := by
  induction E with
  | done => exact PUnit.unit
  | more p tail ih =>
    let e := p.output_eq z.1
    let c := (tail z.1).termChain (data.2 z.1) z.2
    have transport {N M Y : Network} (h : N = M) (c : TermChain R M Y) (r : ChainOrders c) :
        ChainOrders (h.symm ▸ c : TermChain R N Y) := by cases h; exact r
    exact ⟨e.symm ▸ siteOrder (p.next z.1), transport e c (ih z.1 (data.2 z.1) z.2)⟩

end PairSimulation.LocalHistory

namespace PairSimulation.TraversalRows

open BurstRAM BurstRAM.PrivateRAM NetworkKernel LocalHistory Compression
open scoped Fin.CommRing

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}
variable {N Y : Network}

/-- The chronological output DFS layers of the selected term chain, using each pass's placement
fibers and site order. -/
def stepLayers {N Y : Network} (c : TermChain A N Y) (r : ChainParsers κ c) (ords : ChainOrders c)
    (initial : Order N.Site) : List Layer :=
  match c with
  | .done _ => []
  | .more _ _ tail => stepLayer initial ords.1 r.1 :: stepLayers tail r.2 ords.2 ords.1

/-- The complete selected row layout formed by prepending the initial cursor leaf layer to the
pass output layers. -/
def chainLayers (c : TermChain A N Y) (r : ChainParsers κ c) (ords : ChainOrders c)
    (initial : Order N.Site) : List Layer := leafLayer initial :: stepLayers c r ords initial

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalSelectedOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The order of placement fibers throughout a selected compressor branch

The shrink and refresh readers both enumerate children in the numerical order
of the preceding state. Joining procedures and repeating the compression block
preserve these orders along each branch of the selected kernel history.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel Compression

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

open Classical in
/-- Every child list uses the restriction of the numbering at its input layer. -/
def OrderedChildren {N Y : Network} (c : TermChain R N Y) (r : ChainParsers κ c)
    (orders : ChainOrders c) (old : Order N.Site) : Prop :=
  match c with
  | .done _ => True
  | .more t _ tail =>
    (∀ v, r.1.order.children v = old.restrict (fun u => v = t.place u)) ∧
      OrderedChildren tail r.2 orders.2 orders.1

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (castParsers)

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

end PairSimulation.LocalHistory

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

theorem oldCount_eq : oldCount X = newCount X * capacity a := by
  simp only [oldCount, newCount, capacity, packingLaneBits, Shrink.colors, Shrink.J, pow_add]
  ring

/-- Enumerate packed sites by base vertex, tag, and residual lane to index the count and child
rows. -/
abbrev newOrder : Order (Shrink.Packed X.Base a g) := ⟨newCount X, (Shrink.packedIndex X.baseIndex).symm⟩

/-- Bounds placing the count column after the old-site owner column and the rectangular child
table after the counts, all within the word address space. -/
structure Areas (shrink : Fin 14 → Word w) (counts rows : Word w) : Prop where
  ownerEnd : (shrink 10).val + oldCount X ≤ counts.val
  countEnd : counts.val + newCount X ≤ rows.val
  rowEnd : rows.val + newCount X * capacity a ≤ 2^w

variable {X} {shrink : Fin 14 → Word w} {counts rows : Word w}

/-- With contiguous fresh arrays the directory occupies one word per old child and one
count per new position. The first free address is `start + newCount X + oldCount X`. -/
theorem Areas.packed (start : ℕ) (afterOwners : (shrink 10).val + oldCount X ≤ start)
    (room : start + newCount X + oldCount X ≤ 2^w) :
    Areas X shrink (Fin.ofNat _ start) (Fin.ofNat _ (start + newCount X)) := by
  have positive : 0 < oldCount X := Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos _)
  have hc : (Fin.ofNat (2^w) start).val = start := Nat.mod_eq_of_lt (by omega)
  have hr : (Fin.ofNat (2^w) (start + newCount X)).val = start+newCount X := Nat.mod_eq_of_lt (by omega)
  exact ⟨by simpa only [hc] using afterOwners, by rw [hc, hr],
    by simpa only [hr, ← oldCount_eq X] using room⟩

theorem Areas.sizes (h : Areas X shrink counts rows) :
    oldCount X < 2^w ∧ newCount X < 2^w ∧ capacity a < 2^w := by
  have hn : 0 < newCount X := Nat.mul_pos Fintype.card_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have hc := Nat.le_mul_of_pos_left (capacity a) hn
  have ho := h.ownerEnd
  have hv := h.countEnd
  have hr := h.rowEnd
  have := counts.isLt
  have := rows.isLt
  omega

variable (X)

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

theorem next_length : (siteOrder Y).length = newCount X := by
  change Fintype.card (X.Base × BitWord (Shrink.J a)) * 2^g =
    Fintype.card X.Base * (2^(Shrink.J a)*2^g)
  rw [Fintype.card_prod, Fintype.card_congr (bitWordFinEquiv (Shrink.J a)), Fintype.card_fin, Nat.mul_assoc]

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

variable (p : Fin t → Params w) (ref : Memory w)

section Graph

variable {a g : ℕ} (X : State a (a+g)) (ties : Fin t ≃ Tie (2^a))
  (q : Fin 8 → W w) (out : W w)

def halfSlot (s : X.Base × BitWord g) (e : Tie (2^a)) : DyadicArc X.Base (BitWord g) a :=
  ((s,tieTarget e),tieSource e)

end Graph

end CompressorRecords.PortRefresh.DemandScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native execution of a complete term-descriptor visit

The strided worker uses one fixed pass table for all motif ordinals.
Its only nondeterministic instructions read the selected outer vector.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM PrimedCounter
open MotifGrid MotifBlocks MotifConversion MotifSelector
open scoped Fin.CommRing

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {d n w : ℕ}

/-- Row arithmetic in a strided scan agrees with the natural addresses reduced to words. -/
theorem strided_addresses (w src dst srcStride dstStride i : ℕ) :
    let addr : Fin 4 → BurstRAM.Word w := ![src,srcStride,dst,dstStride]
    source addr (i : BurstRAM.Word w) = Fin.ofNat _ (src+i*srcStride) ∧
      base addr (i : BurstRAM.Word w) = Fin.ofNat _ (dst+i*dstStride) := by
  dsimp only
  change ((i : BurstRAM.Word w) * srcStride + src) = ((src+i*srcStride : ℕ) : BurstRAM.Word w) ∧
    ((i : BurstRAM.Word w) * dstStride + dst) = ((dst+i*dstStride : ℕ) : BurstRAM.Word w)
  simp [Nat.cast_add,Nat.cast_mul,add_comm]

end CompressorRecords.TermWorker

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

def address (port : Bool) (i : Fin (D*dH)) : W w :=
  (if port then I.targetPort else I.reverseSlot) + word i.val

def value (port : Bool) (i : Fin (D*dH)) : W w :=
  let dst := E.reverse (finProdFinEquiv.symm i)
  if port then word dst.1.val else word dst.2.val

end CompressorRecords.PortRefresh.ExpanderROM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshBaseOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable (p : Fin 6 → Word w)

def writeBase (m : Memory w) (i j shift : Word w) : Memory w :=
  writeMemory (writeMemory (writeMemory m (T.baseOut+i) j) (T.baseIn+j) i) (T.shift+i) shift

end CompressorRecords.BaseOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshMapOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The independent slot vectors in the private argument buffer of a node. -/
def NodeFields (A : Arena) (node : ℕ) (X : State a l) (v : X.network.Site)
    (z : X.network.Half v) (mem : BurstRAM.Word w → BurstRAM.Word w) : Prop :=
  ∀ dir j (i : Fin (X.halfWidth v dir j)),
    mem ((A.fieldAddress X v node dir j+i.val : ℕ) : BurstRAM.Word w) =
      PrimedInputRAM.encodeBit w (fieldBits X v z dir j i)

end CompressorRecords.RefreshMapOperands

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnlineRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological execution of the online descriptor program

Each selected phase contributes the actual branch stream of its worker.
The row input is computed by the recipe in the memory left by the
preceding phase. One final empty-choice calendar call accepts at the
exclusive ordinal bound. The total work bound uses the maximum number
of metadata reads among the fixed recipes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online.Run

open BurstRAM

variable {d initial phases w : ℕ} {C : Catalog d}
variable (plan : Config C initial phases) (ports : Ports w)
local notation "q₀" => initial+phases

/-- The next phase is verified in the previous worker's computed post-memory. -/
def Valid (cap : ℕ) : Memory w → List (Step d q₀ w) → Prop
  | m, [] => m ports.rows.val ≤ m ports.ordinal.val
  | m, step :: rest => step.Valid plan ports cap m ∧ Valid cap (post C q₀ ports step.row) rest

/-- Follow the scheduled rows in order and return the memory left when the last worker hands
control back to the calendar. An empty run returns its entry memory. -/
def finalMemory : Memory w → List (Step d q₀ w) → Memory w
  | m, [] => m
  | _, step :: rest => finalMemory (post C q₀ ports step.row) rest

/-- Uniform metadata-read bound depends only on the finite set of recipes. -/
def maxReads := Finset.univ.sup fun j ↦ (plan.recipes j).2.reads

/-- Sum the number of source-worker calls and their memory probes over all selected rows,
before charging for calendar and dispatch work. -/
def sourceCost (steps : List (Step d q₀ w)) :=
  (steps.map fun step ↦ RAMBuckets.cost Report.probes step.row.reports).sum

end CompressorRecords.Schedule.Online.Run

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

/-- Directory row for replaying this visit, using the recipe input computed from the given
ports and memory. -/
def row (ports : Ports w) (m : Memory w) (rs : List (Report w)) : Directory.Row A.size w :=
  ⟨Online.rowInput A.plan ports m v.phase,v.phase,v.fuel,v.choices,rs⟩

end Visit

end CompressorRecords.SourceOnline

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

def loadList (is : List (Fin (k+1))) (cache : Fin (k+1) → Word w) :=
  fun j => if j ∈ is then value load p s m j else cache j

end CompressorRecords.FlatRows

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

def preEvents (p : Fin 6 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  [.tick,.tick,.tick,.read (p 0+i) (owner p m i),.tick,.tick,.read (p 1+i) (pivot p m i),
   .tick,.tick,.read (p 4+owner p m i) (lengthAt p m i),.tick,.tick,.tick,.tick,.tick]

def walkEvents (m : Memory w) (ptr : Word w) : ℕ → List (Event w)
  | 0 => []
  | n+1 => [.read ptr (m ptr.val),.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick] ++ walkEvents m (ptr+1) n

end CompressorRecords.PortRankRAM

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

variable {V H Tag L : Type} {d c n A : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (dd : P.ThickNumbering)

variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

def offset (site : Site V Tag L ≃ Fin n) (stride : ℕ) (a : Arc V H Tag L d c) : ℕ :=
  (bucketIndex site (bucketOf P a)).val * stride + rankOf P cd dd a

end CompressorRecords.BundleWidthScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Whole-level calendar visits for the shrinking AB slice bank

Each fixed field count or rank pair contributes one catalog visit. The global
cursor ranges over assigned bundles. Register operands are computed from
that ordinal and the level's four sorted width/offset heads.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM PhaseRecipe BlockPlanner
open IndexedStarts ShrinkABSliceTable SliceRAM
open scoped Fin.CommRing

variable {w : ℕ}

variable (I : Inputs) (pub : Fin 5 → Word w) (s : Word w) (mem : Memory w)

/-- The recipe expressions evaluate to the actual row count, bank origin, and old and AB column
heads and strides. -/
structure Describes (t p : Fin 5 → Word w) (rows first : ℕ) : Prop where
  rowsAt : I.rows.eval pub s mem = (rows : Word w)
  start : I.firstBank.eval pub s mem = (first : Word w)
  oldStarts : I.oldStarts.eval pub s mem = t 3
  oldWidths : I.oldWidths.eval pub s mem = t 2
  oldStride : I.oldStride.eval pub s mem = t 1
  newStarts : I.newStarts.eval pub s mem = p 4
  newWidths : I.newWidths.eval pub s mem = p 3
  newStride : I.newStride.eval pub s mem = p 1

/-- The flat worker's concrete public words obtained by evaluating its affine parameter
expressions and fixed local index in the reference memory. -/
def evaluated {k : ℕ} (par : Fin k → Affine) (localIdx : ℕ) : FlatRows.Public k w :=
  fun j => (arguments par localIdx j).eval pub s mem


end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def store (p : Fin 11 → Word w) (snapshot m : Memory w) (i : Word w) : Memory w :=
  writeMemory (writeMemory m (p 9+i) (bucket p snapshot i)) (p 10+i) (key p snapshot i)

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandGatherCall
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gathering the two demand widths of a shrinking motif

Each visit copies a pair of words from two strided source arrays into adjacent
cells of the demand array. The cursor enumerates rows and columns in row-major
order. The visit reads both widths before writing the pair, so its memory
formula holds even when source and destination addresses coincide.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkDemandGather

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Instantiate the demand-gather worker with the six words giving its column count, source
strides and bases, and dense output base. -/
def program (p : Fin 6 → Word w) := (pass.table.instantiate w p).program

theorem visit_trace (p : Fin 6 → Word w) (i : Word w) (m : Memory w) :
    ∃ rs m', trace p i ops (fun _ ↦ 0) m = some ((visits p i m).events, rs, m') ∧
      rs 0 = i+1 := by
  simp (config := { decide := true }) [ops, trace, visits, src, dst, Op.effect,
    Function.update, BinaryOp.eval, List.replicate_succ]
  rfl

end CompressorRecords.ShrinkDemandGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandGather
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gathering the two rectangular shrink demands in motif order

The AB and CD rectangles may use different strides. Each visit reads one
cell of each rectangle and writes both values into the next dense demand
row. The output is disjoint from both sources. Source padding is never read.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkDemandGather

open BurstRAM BurstRAM.PrivateRAM

variable {w B Q : ℕ} {p : Fin 6 → Word w}

theorem source_bounds (L : Layout B Q p) {i : ℕ} (hi : i < B*Q) (s a : Fin 6)
    (stride : Q ≤ (p s).val) (fit : (p a).val+B*(p s).val ≤ 2^w)
    (apart : (p a).val+B*(p s).val ≤ (p 5).val ∨ (p 5).val+2*(B*Q) ≤ (p a).val) :
    (src p (word i) s a).val = sourceCell p Q i s a ∧
      (sourceCell p Q i s a < (p 5).val ∨ (p 5).val+2*(B*Q) ≤ sourceCell p Q i s a) := by
  have hq : 0 < Q := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hi
  have ho := packed_lt ((Nat.div_lt_iff_lt_mul hq).mpr hi) ((Nat.mod_lt i hq).trans_le stride)
  have hx : i < 2^w := by have := L.denseFit; omega
  have hv : (word (w := w) i).val = i := Nat.mod_eq_of_lt hx
  have hdiv : (BinaryOp.div.eval (word i) (p 0)).val = i/Q := by
    change ((word (w := w) i).val / (p 0).val) % (2^w) = _
    rw [hv, L.columns, Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt hx)]
  have hmod : (BinaryOp.mod.eval (word i) (p 0)).val = i%Q := by
    change ((word (w := w) i).val % (p 0).val) % (2^w) = _
    rw [hv, L.columns, Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt hx)]
  constructor
  · simp only [src, Fin.val_add, Fin.val_mul, hdiv, hmod, Nat.mod_add_mod, Nat.add_mod_mod, sourceCell]
    apply Nat.mod_eq_of_lt
    omega
  · unfold sourceCell
    omega

theorem dest_bounds (L : Layout B Q p) {i : ℕ} (hi : i < B*Q) :
    (dst p (word i)).val = (p 5).val+2*i ∧ (dst p (word i)+1).val = (p 5).val+2*i+1 := by
  have h := L.denseFit
  have hv : (word (w := w) i).val = i := Nat.mod_eq_of_lt (by omega)
  have h₁ : (dst p (word i)).val = (p 5).val+2*i := by
    rw [dst, Fin.val_add, Fin.val_add, hv, Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨h₁, by rw [Fin.val_add, h₁, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]⟩

theorem step (L : Layout B Q p) {ref mem : Memory w} {i : ℕ} (hi : i < B*Q)
    (old : Prefix p Q i ref mem) : Prefix p Q (i+1) ref (after mem (visits p (word i) mem).events) := by
  obtain ⟨ha, fa⟩ := source_bounds L hi 1 3 L.abStride L.abFit L.abApart
  obtain ⟨hb, fb⟩ := source_bounds L hi 2 4 L.cdStride L.cdFit L.cdApart
  obtain ⟨hd, he⟩ := dest_bounds L hi
  have hA := old.frame (sourceCell p Q i 1 3) (by omega)
  have hC := old.frame (sourceCell p Q i 2 4) (by omega)
  rw [visit_after]
  constructor
  · intro j hj
    simp only [writeMemory, ha, hb, hd, he, hA, hC]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with heq | h
    · subst j
      simp
    · simpa only [ite_eq_right (show (p 5).val+2*j ≠ (p 5).val+2*i by omega),
        ite_eq_right (show (p 5).val+2*j ≠ (p 5).val+2*i+1 by omega),
        ite_eq_right (show (p 5).val+2*j+1 ≠ (p 5).val+2*i by omega),
        ite_eq_right (show (p 5).val+2*j+1 ≠ (p 5).val+2*i+1 by omega)] using old.rows j h
  · intro a h
    simpa only [writeMemory, hd, he, ite_eq_right (show a ≠ (p 5).val+2*i by omega),
      ite_eq_right (show a ≠ (p 5).val+2*i+1 by omega)] using old.frame a (by omega)

end CompressorRecords.ShrinkDemandGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The two scattered classes reuse the gathered keys after the rank scan. -/
def absoluteBank (z : ShrinkRankSpace.Shape) (w : ℕ) : Fin 7 → Word w :=
  ![z.owner,z.ranks,z.key,z.Q,z.gathered,(2^z.degreeBits : ℕ),(2^z.residualBits : ℕ)]

end Readback

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBlockInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Connecting the shrinking passes to the fixed block

A single persistent arena starts with the two greedy directories. The
ranked AB and CD inputs determine the fused motif worker's term addresses.
The stored terms determine the score, selected placement, arc roles and
child directory. All later slot visitors read the same common layout bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBlockInputs

open BurstRAM PhaseRecipe BlockPlanner Compression Compression.ShrinkMotif

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  (F : DescriptorSpace.Shape) (i : Fin S.steps)

theorem termVisits_length (origin : Expr) : (termVisits B i origin).length = 2 := rfl

end CompressorRecords.ShrinkBlockInputs

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingNative
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed native surviving-slice visit for one subdivision

Each of the four role passes has a constant public bank. Its ordinal gives
the dense motif number and subdivision index. Four reads obtain the absolute
arc number, the common layout, the repetition word and the selected payload.
The call writes the balanced width and both endpoint directories directly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe PhaseRecipe
open scoped Fin.CommRing

variable {w : ℕ}

/-- The fixed role and subdivision count accompany the level's array heads. -/
def params {n A : ℕ} (T : Allocation w n A) (t : Fin 4) (abs layout : Word w) : Public w :=
  ![T.subdiv t,t.val,T.termBase,T.termStride,abs,layout,T.selectors,T.widthBase,T.stride,T.widthEnd,T.recordStride]

/-- Event report and return word for a surviving-piece call at the supplied cursor and memory. -/
abbrev report (p : Public w) (st : Word w) (m : Memory w) := ScatterCall.report lines writes 44 p st m

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermSelection
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

local notation "roles" => ShrinkSliceArrays.supplyRoles
local notation "demand" => ShrinkTermInputs.demand X

/-- The word-fit constant supplied by the native term-scan theorem for shrinking motifs with
two demand coordinates. -/
noncomputable def fitConstant :=
  (TermWorker.scan_native F finTwoEquiv roles demandMass_pos supplyMass_pos).choose

/-- Identify a term choice at each shrinking motif with the same choices in the dense physical
scan order. -/
noncomputable def reindex : X.ShrinkSelection F ≃ TermRecordScan.Choices F demand :=
  Equiv.piCongrLeft' (fun m => ↥(outerIndices F (X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth m)))
    (ShrinkMotifOrder.entries X).symm

end CompressorRecords.ShrinkTermSelection

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Ordinary new outgoing slot number: site first, local slot second. -/
def portIndex : ((V × Tag) × L) × Fin degree ≃ Fin ((N*(J*nL))*degree) :=
  ((((Equiv.prodAssoc V Tag L).trans (siteIndex vertices tags lanes)).prodCongr (Equiv.refl _))).trans finProdFinEquiv

end CompressorRecords.SlotWidthScan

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

namespace SourceOnline.Visit

variable {A : BlockPlanner.Script} {w : ℕ}

/-- Form a script visit from a native worker, transporting its operands to the matching catalog
entry. -/
def ofWorker (j : Fin A.size) (W : Pass) (hw : A.catalog j = W) (fuel : ℕ) (start stop : Word w)
    (params : Fin W.params → Word w) (choices : List (List Bool)) : SourceOnline.Visit A w :=
  ⟨j,fuel,start,stop,fun i ↦ params (Fin.cast (congrArg Pass.params hw) i),choices⟩

end SourceOnline.Visit
end CompressorRecords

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

def blockStart (B : S.Templates) (t : ℕ) :=
  (BlockProgram.script B).initial.length + t * (BlockProgram.script B).block.length

def shrinkPrefix (B : S.Templates) (j : ℕ) := ((List.finRange S.steps).take j).flatMap (BlockProgram.shrink B)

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

theorem SourceBankFrame.Stable.framed {lo : ℕ} {m : Memory w} {rs : List (Report w)}
    (base : Word w) (h : SourceBankFrame.Stable lo m rs) :
    SourceBankFrame.Stable lo m (OnlineWorkspace.framed base m rs) := by
  induction rs generalizing m with
  | nil => trivial
  | cons r rs ih =>
    rw [OnlineWorkspace.framed,SourceBankFrame.Stable,(Workspace.report_effect base m r).2.2.2.1]
    exact ⟨h.1,ih h.2⟩

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedDirectoryHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {B f hf} {L : Layout} {base : ℕ} {raw raw' : Memory w}

variable {initial : TaggedLayer} {past : List (SelectedLevel B f hf)} {v : SelectedLevel B f hf}

structure Stored (L : Layout) (base i : ℕ) (v : SelectedLevel B f hf) (m : Memory w) where
  dir : LevelDirectory v m base
  within : (dir.pub 5).val+(dir.pub 2).val*(dir.pub 4).val ≤ levelStart L (i+1)
  lower : levelsBase L ≤ (dir.pub 1).val
  old : m (levelStart L i+21) = dir.pub 0
  directory : m (levelStart L i+22) = dir.pub 2 ∧ m (levelStart L i+24) = dir.pub 3 ∧
    m (levelStart L i+25) = dir.pub 5 ∧ m (levelStart L i+26) = dir.pub 4

open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

end CompressorRecords.SelectedDirectoryHistory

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

abbrev same (pub : Fin 5 → Word w) (state : Word w) (mem original : Memory w) (e : Expr) :=
  e.eval pub state mem = e.eval pub state original

/-- The only old-header reads in the compiled expressions. -/
structure Inputs (step : ℕ) (pub : Fin 5 → Word w) (state : Word w) (mem original : Memory w) : Prop where
  vertex : same pub state mem original (vertices step)
  deg : same pub state mem original (degree step)
  lane : same pub state mem original (lanes step)
  residual : same pub state mem original (residualLanes step)
  arena (j : Fin 6) : same pub state mem original (BlockProgram.arena B step j)
  next : same pub state mem original (atLevel (step+1))

open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (recordsEnd)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (firstRecord)

end CompressorRecords.BlockHeadStability

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadReads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Read footprints of the shrinking and refresh head formulas

The online recipe can read its pitch and the graph data suffix. The four
level scalars and six table pointers lie in that suffix, as does the
selected shrinking layout bit. Arithmetic on these operands makes no
additional external reads.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockHeadReads

open BurstRAM BurstRAM.PrivateRAM DescriptorSpace PhaseRecipe Schedule BlockPlanner Compression LevelFields
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (recordsEnd)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (firstRecord)

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {A : Script} {L : Layout} {base state : Word w} {m : Memory w} {first : ℕ}

structure Inputs (step : ℕ) (d : ℕ → Prop) (p : Fin 5 → Word w) (s : Word w) (mem : Memory w) : Prop where
  vertex : (vertices step).ReadsFrom d p s mem
  deg : (degree step).ReadsFrom d p s mem
  lane : (lanes step).ReadsFrom d p s mem
  residual : (residualLanes step).ReadsFrom d p s mem
  arena (j : Fin 6) : (BlockProgram.arena B step j).ReadsFrom d p s mem

end CompressorRecords.BlockHeadReads

end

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

abbrev chosen := ShrinkBlockInputs.selectedInputs B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0)

end CompressorRecords.PublishedHeads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ten selected-score visits as a chronological native walk

The one-shot calendar programs return cursor one. Their memory operations
coincide with the clear and comparison operations in the score calculation.
The eight strided scans use exactly the original reports.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScorePackets

open BurstRAM BlockPlanner PhaseRecipe TermScores

/-- The planner visit implementing a score stage on the selected plan’s term and accumulator
tables. -/
def Stage.visit (I : SelectedPlan.Inputs) : Stage → Visit
  | .clear => SelectedPlan.clear I
  | .axis j => SelectedPlan.axis I j
  | .compare => SelectedPlan.compare I

/-- The ten score visits obtained by translating the ordered score stages into planner visits
for the supplied inputs. -/
def visits (I : SelectedPlan.Inputs) := stages.map (Stage.visit I)

theorem visits_eq (I : SelectedPlan.Inputs) :
    visits I = [SelectedPlan.clear I] ++ List.ofFn (SelectedPlan.axis I) ++ [SelectedPlan.compare I] := by
  simp [visits,stages,Stage.visit]

end CompressorRecords.ScorePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreVisits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Typed planner launches for the score workers -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScorePackets

open scoped Fin.CommRing

open BurstRAM TermScores SourceTransport SourceOnline DescriptorSpace PhaseRecipe

variable {w : ℕ} (I : SelectedPlan.Inputs) (pub : Fin 5 → Word w) (st : Word w) (mem : Memory w)

variable (T : Tables w) (n : ℕ)

/-- Relates the planner operands to the native score table by matching the term base, motif
count, term stride, selector width, score base, and layout cell. -/
structure Readback : Prop where
  term : I.termBase.eval pub st mem = T.termBase
  rows : I.motifs.eval pub st mem = word n
  stride : (I.termStride : Word w) = T.termStride
  selectors : (I.selectorBits : Word w) = T.selectorBits
  score : (SelectedPlan.scoreBase I).eval pub st mem = T.scoreBase
  cell : (SelectedPlan.layoutCell I).eval pub st mem = T.levelCell

end CompressorRecords.ScorePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native sources for dense shrinking visits

Each stage indexes its worker in the block planner. The first ten stages
replay the placement, rank and width reports from the physical shrinking
run, starting in the memory left by the two greedy assignments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan.Scheduled

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr)

variable {a} {w g : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ)

local notation "Z" => ShrinkInput.plan X start

/-- Exclusive cursor bound for the stage, determined by its scan over sites, ports, bucket
counts or bundle fields. -/
def Stage.limit : Stage → ℕ
  | .positions => Fintype.card X.Base * 2^(packingLaneBits a g)
  | .clear => 2*(Z).B
  | .classify | .collect | .gather | .rank | .scatter | .absolute => (Z).A
  | .thickPrefix => (Z).B * thickCount a
  | .motifPrefix | .ab => (Z).B * (Z).Q

end CompressorRecords.ShrinkBundlePlan.Scheduled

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

/-- The four post-comparison visits write placements, write role rows, clear child counters,
then collect children by their new site. -/
def tail (a : ℕ) := [SelectedPlan.placement I,SelectedPlan.roles I,SelectedPlan.clearChildren I,SelectedPlan.children I a]

theorem split : SelectedPlan.visits I a =
    ([SelectedPlan.clear I]++List.ofFn (SelectedPlan.axis I)++[SelectedPlan.compare I]) ++ tail I a := by
  simp only [SelectedPlan.visits,tail,List.append_assoc,List.cons_append,List.nil_append]

variable (D : ℕ → Prop) (pub : Fin 5 → Word w) (st : Word w)

variable (L : DescriptorSpace.Layout)

/-- The entry memories for the four tail visits, taken after scoring, after placement, after
writing roles, and after clearing child counters. -/
def inputs (m : Memory w) (p : SelectedStage.Passes w) (q : SelectedFinish.Passes w) :=
  [p.afterScores m,p.afterPositions m,p.final m,q.middle (p.final m)]

/-- The source reports from placement, role writes, child-counter clearing, and child
collection concatenated in execution order. -/
def reports (p : SelectedStage.Passes w) (q : SelectedFinish.Passes w) :=
  p.positions ++ (p.roles ++ (q.clear ++ q.collect))

end CompressorRecords.SelectedTailPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The refresh pass that installs the singleton immediate-preimage directory in table four of
the refresh level. -/
abbrev stage := BlockProgram.refreshPlacement S.steps (BlockProgram.arena B S.steps 4)

end CompressorRecords.RefreshPlacement

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeChildPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordered arguments at the child addresses in a descriptor row

Each child keeps its old site number, its actual outgoing and incoming
half-wire coordinates, and its absolute DFS node. Machine writes to these
addresses give the same scratch update as the logical list of packets.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildScan

open BurstRAM BurstRAM.PrivateRAM LocalHistory Compression TraversalRows DFS
open scoped Fin.CommRing

variable {w a g endAddr : ℕ} (X : State a g)

/-- Forms a child record from a network half-wire assignment by reading its coordinates in the
outgoing and incoming incidence orders of the site. -/
noncomputable def Child.ofHalf (u : X.network.Site) (h : X.network.Half u) : Child X :=
  ⟨u, fun i => fieldBits X u h i.1 i.2⟩

end PairSimulation.NodeArguments.ChildScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTypedVertexJobs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Half-wire packets in the selected vertex traversal

At a visit the input packet names the current row and contains its actual
outgoing and incoming half-wire bits. Its children receive the old halves
chosen by this occurrence, in placement-fiber order. Running the resulting
jobs in preorder consumes the root and preserves every pending suffix.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel Compression NodeArguments
open scoped Fin.CommRing

variable {L : Type}

variable {A : Type*} [CommRing A] [Fintype L] {κ : L → A} {N Y : Network}

/-- Encode one old vertex's half-wires in the term parser's slot order. -/
noncomputable def TermParsers.halfBits {t : Term A N} (r : TermParsers κ t) (u : N.Site)
    (z : N.Half u) : List Bool :=
  (half N u (r.order.outgoing u) (r.order.incoming u) r.payload).encode z

/-- A packet for each old site in this particular placement fiber. The halves
in the packet are those selected by this visit's placed assignment. -/
noncomputable def TermParsers.childPackets {t : Term A N} (r : TermParsers κ t)
    (previous : N.Site → ℕ) (v : t.output.Site) (a : Placed t.place N.Half v) : List Packet :=
  List.ofFn fun j => let u := (r.order.children v).entries j
    ⟨previous u.val, r.halfBits u.val (a u.val u.prop)⟩

open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments (fiber_encode)

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLevelOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Order of the selected compressor levels

The native calendar repeats a fixed list of pass types. Choices alter the
data of the next level but preserve the scheduled order. The first indices
in a block enumerate shrinking transitions in increasing order, and the
last index is its refresh.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open Compression PairSimulation.LocalHistory
open _root_.OAI.Computability.VPVNP.CompressorRecords (bindOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (idOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (passOriginsOfPass)
open _root_.OAI.Computability.VPVNP.CompressorRecords (shrinkOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (refreshOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (prefixOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (blockOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (repeatOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.seq)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.reindex)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

def OrderMatches {a g b n : ℕ} {X : State a g} : (E : StateExecution R b n X) →
    PassOrigins B f hf E → List ℕ → Prop
  | .done _, _, js => js = []
  | .more _ tail, o, js => ∃ rest, js = o.1.ordinal :: rest ∧ ∀ i, OrderMatches (tail i) (o.2 i) rest

variable {a b l d : ℕ} {μ : ℝ}

abbrev ProcedureOrder {P : Procedure R a b l d μ} (o : ProcedureOrigins B f hf P) (js : List ℕ) :=
  ∀ g n h X, OrderMatches (P.run g n h X) (o g n h X) js

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceVisits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native whole-bundle segments of the AB calendar -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM BlockPlanner
open ShrinkABSliceTable IndexedStarts SliceRAM

variable {w m n rows first : ℕ}

/-- The local worker's concrete operand words for a single bundle, using its actual input
columns and bank address. -/
def Stage.data (t p : Fin 5 → Word w) (i : Fin rows) (first : ℕ) : (j : Stage m n) → Fin j.pass.params → Word w
  | .clear _ => fun _ => bank first m n i.val
  | .pair _ => IndexedStarts.pair (columns t p i.val) (bank first m n i.val) m n
  | .refs _ => IndexedStarts.adj (bank first m n i.val) m n

/-- Executing the stage's flat worker from zero with one empty choice stream per bundle
produces the specified source reports. -/
def Source (I : Inputs) (pub : Fin 5 → Word w) (state : Word w) (ref : Memory w) (rows cap : ℕ)
    (j : Stage m n) (mem : Memory w) (rs : List (Report w)) : Prop :=
  let v := stage I j
  let M := v.worker.table.instantiate w (fun a => (v.params a).eval pub state ref)
  runSegment M.program cap (some 0) mem (List.replicate rows []) = some rs

open scoped Fin.CommRing

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledSliceRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Traffic of the flattened slice workers

All AB operands are affine functions of the global bundle ordinal. The
flattening prologue uses registers for these operands. Each surviving-role
worker reads the selected term and writes the thirteen cells of a piece.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkABSliceRecipe SliceRAM
open ShrinkSliceSweep

variable {w : ℕ}

open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (wordStores)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (reads)

/-- The actual AB stage table runs once over all global bundle ordinals. This
accepts the physical operands installed by the scheduled recipe. -/
def ABSource {m n : ℕ} (I : Inputs) (rows : ℕ) (j : Stage m n) (mem : Memory w)
    (rs : List (Report w)) : Prop :=
  ∃ bank : Fin (stage I j).worker.params → Word w,
    runSegment ((stage I j).worker.table.instantiate w bank).program (abFuel j)
      (some 0) mem (List.replicate rows []) = some rs

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkOutputBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Constructing the next shrinking incidence directory from selected term rows

The width sweep reads the ten words written for each admitted motif. Its
absolute split rows feed the ordered-slot passes in the same memory. All
old directories below the new width rectangle and all interval records
of the sweep survive the slot construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotOwners SlotLevel ShrinkSlots
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkSliceSweep

variable {a b g w : ℕ} {k : Type*} [_root_.Field k] {factor δ : ℝ}
variable (X : State a (packingLaneBits a g))
variable (F : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection F)
variable (term : Word w) (stride role retained : ℕ)

local notation "sh" => levelShape (b := b) X
local notation "last" => stop (b := b) X term.val stride role retained

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.instDecidableEqBase_p0
/-- Word bounds on static arithmetic and the current maximum wire width,
independent of the selected branch. -/
structure FitsWords : Prop where
  room : last < 2^w
  selector : F.selectorBits < 2^w
  supply : fieldFactor F * (X.maxWireWidth+1) < 2^w
  lanes : (sh).lanes < 2^w
  tags : (sh).tags < 2^w
  profile : (∑ t, (sh).subdivisions t) < 2^w
  degree : (sh).newDegree < 2^w

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingCells
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cells written for each subdivision of a surviving wire

Every piece writes its own width, offset, interval frame and references. The
source width and source directory header are shared across all pieces. These
repeated writes agree, even when the source width is zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingCells

open BurstRAM SliceSchedule Compression

variable {w b q j k : ℕ} {r : Row w}

/-- The thirteen write destinations for piece `j` in a surviving row. -/
def address (r : Row w) (j : ℕ) : Fin 13 → ℕ :=
  let B := r.bank.val
  let q := r.count.val
  let a := frameHead B 1 q
  ![r.total.val, r.dst.val+j, B, B+1, B+2, B+3+j, B+3+q, B+4+q+j,
    a+3*j, a+3*j+1, a+3*j+2, a+3*q+j, a+4*q+j]

end CompressorRecords.ShrinkSliceSweep.SurvivingCells

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingImage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closed form for the descriptor of a surviving wire

A source field of width `b` meets every target subdivision in the entire
target. Its live reference list is the initial segment of length `min b q`.
Each live target has exactly one reference, its own index.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM SliceRAM SliceSchedule ShrinkSliceArrays Compression

variable {w : ℕ}

/-- Direct numerical readout of a surviving row with one old field. -/
structure SurvivingWords (r : Row w) (b : ℕ) (mem : Memory w) : Prop where
  total : (mem r.total.val).val = b
  widths : ∀ j : Fin r.count.val, (mem (r.dst.val+j.val)).val = splitWidth b r.count.val j
  oldStart : (mem (r.bank.val+3+r.count.val)).val = 0
  newStarts : ∀ j : Fin r.count.val, (mem (r.bank.val+4+r.count.val+j.val)).val =
    j.val*(b/r.count.val) + min j.val (b%r.count.val)
  frames : ∀ j : Fin r.count.val,
    let a := frameHead r.bank.val 1 r.count.val + 3*j.val
    (mem a).val = j.val*(b/r.count.val) + min j.val (b%r.count.val) ∧
      (mem (a+1)).val = 0 ∧ (mem (a+2)).val = splitWidth b r.count.val j
  oldCount : (mem (r.bank.val+2)).val = min b r.count.val
  newCounts : ∀ j : Fin r.count.val, (mem (r.bank.val+3+j.val)).val =
    if j.val < min b r.count.val then 1 else 0
  oldRefs : ∀ j : Fin r.count.val,
    (mem (frameHead r.bank.val 1 r.count.val+3*r.count.val+j.val)).val = j.val
  newRefs : ∀ j : Fin r.count.val,
    (mem (frameHead r.bank.val 1 r.count.val+4*r.count.val+j.val)).val = j.val

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scans of surviving wire subdivisions

Each role has a rectangular pass indexed by the dense motif and the subdivision.
A call writes the cells of one subdivision, including shared fields of its row.
Shared cells receive the same value on every write. The terminal memory therefore
contains every slice of every motif, even for widths smaller than the number of
subdivisions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingPass

open BurstRAM Allocation

variable {w : ℕ} {C : Type*}

variable {n A : ℕ}

variable {E : Fin 4 → Type*}

variable {T : Allocation w n A} {width : Id n → ℕ} {P : ∀ t, Program w (E t)}
variable {fuel : Fin 4 → ℕ} {site : Fin 4 → Report w → Prop} {ts : List (Fin 4)}
variable {m out : Memory w} {batches : List (List (Report w))}

/-- Local specification of the native program at a dense motif and subdivision.
The single ordinal is computed from these two indices without external advice. -/
def One (T : Allocation w n A) (width : Id n → ℕ) (ready : Memory w → Prop) (t : Fin 4)
    (P : Program w C) (fuel : ℕ) (site : Report w → Prop) : Prop :=
  ∀ (i : Fin n) (j : Fin (T.subdiv t)) (m : Memory w), ready m → ∃ es,
    let k := i.val*T.subdiv t+j.val
    let r : Report w := ⟨es,some (Fin.ofNat _ (k+1))⟩
    execute P fuel (P.start (Fin.ofNat _ k)) m [] = some r ∧ site r ∧
      (∀ f, (after m es (SurvivingCells.address (T.row (i,t)) j.val f)).val =
        SurvivingCells.value (width (i,t)) (T.subdiv t) j.val f) ∧
      ∀ x, (∀ f, x ≠ SurvivingCells.address (T.row (i,t)) j.val f) → after m es x = m x

end CompressorRecords.ShrinkSliceSweep.SurvivingPass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Address decoding for a surviving-subdivision visit

The quotient and remainder of the call's ordinal locate the dense motif and
its subdivision. The motif's absolute arc identifier addresses the width
table, while its dense number addresses the interval frame.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM BurstRAM.PrivateRAM Allocation
open scoped Fin.CommRing

variable {w n A : ℕ}

/-- The three inputs needed by the surviving-row visits at one level. -/
structure Inputs (T : Allocation w n A) (abs layout : Word w) (width : Id n → ℕ)
    (mem : Memory w) : Prop where
  absolute : ∀ i : Fin n, (mem (abs.val+i.val)).val = (T.absolute i).val
  side : (mem layout.val).val = T.layout.toNat
  width : ∀ (i : Fin n) (t : Fin 4),
    (mem (T.termStart i+1)*T.selectors + mem (T.termStart i+2+(T.layout.toNat*4+t.val))).val = width (i,t)

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingVisit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A physical surviving subdivision call

The same table reads the four physical inputs on every ordinal. Its thirteen
stores write the width, the interval fields and the two compact references at
their exact addresses. All other external words retain their previous values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM Allocation
open scoped Fin.CommRing
variable {w n A : ℕ}

/-- Instantiate the surviving-piece table with the selected role and the allocation's actual
array heads. -/
abbrev program (T : Allocation w n A) (t : Fin 4) (abs layout : Word w) :=
  (pass.table.instantiate w (params T t abs layout)).program

/-- Addresses of the common layout word, the absolute-ID table, and the ten fields of each
motif term. -/
def readRegion (T : Allocation w n A) (abs layout : Word w) (x : ℕ) : Prop :=
  x = layout.val ∨ (abs.val ≤ x ∧ x < abs.val+n) ∨ ∃ i : Fin n, T.termStart i ≤ x ∧ x < T.termStart i+10

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkAllocatedTables
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separate AB, surviving-width and ordered-slot tables in the physical block

The block calendar builds the AB intersections before its four surviving
role scans. Each table has its own advised base address. The incidence
directory, endpoint lists, and both kinds of interval descriptors are
readable in the same final memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif MotifBlocks MotifGrid
open BurstRAM PhaseRecipe ShrinkSliceSweep ShrinkBlockInputs SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} {δ : ℝ} (X : State (a i) (packingLaneBits (a i) g))
variable (ready : Ready (2^(a i)) (Shrink.colors (a i)) (2^(b i)) δ) (sel : SelectedScore.Selection B X)
variable (term stride abs : Word w) (T : IncidenceDirectory w) (start : ℕ)

variable {F : DescriptorSpace.Shape} {origin abArena : Expr} {pub : Fin 5 → Word w} {state : Word w} {ref : Memory w}

/-- The successive reports of the AB phase and both output phases. -/
structure TablesRun (w : ℕ) where
  /-- Reports emitted by the initial AB intersection scans before construction of the surviving
  and ordered-slot tables. -/
  intersections : List (Report w)
  /-- The remaining shrinking passes after the AB intersections, including their final memory. -/
  remainder : Passes w

/-- Replay the intersection reports on the input memory to obtain the starting memory of the
remaining passes. -/
def TablesRun.postAB (r : TablesRun w) (mem : Memory w) := after mem (eventLog r.intersections)
/-- The complete report sequence, with the AB intersection scans followed by the remaining
table-building passes. -/
def TablesRun.reports (r : TablesRun w) := r.intersections++r.remainder.reports
/-- The final memory of the remaining passes after the AB, surviving-width and ordered-slot
tables have been built. -/
def TablesRun.final (r : TablesRun w) := r.remainder.final

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTablesPhysical
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocated tables for the AB, surviving-width and ordered-slot passes

At a live shrinking level the selected rows end in table zero. The interval
records and widths fit in the following two tables, and the native slot passes
end in table three. The calendar reads their starting addresses from the same
published header as the prefix. Scalar bounds hold uniformly on the selected
states once the input length reaches the word-capacity threshold.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open BurstRAM Compression BlockPlanner DescriptorSpace ShrinkBlockInputs Schedule
open ShrinkSliceSweep CursorBounds Filter
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (base : Word w) (positions blocks round : ℕ)

local notation "nt" => ShrinkBundlePlan.cap (a i)

/-- Uniform arithmetic capacity for the surviving and AB workers. The address
argument of `fields` is discharged by `table_space` after allocating the level. -/
structure TableArithmetic (w : ℕ) : Prop where
  widthRoom : nt*X.maxWireWidth < 2^w
  fields : ∀ (rowBase : Word w) (stride roles floor : ℕ),
    stop (b := b i) X rowBase.val stride roles floor < 2^w →
      FitsWords (b := b i) X B.shrink rowBase stride roles floor

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceReads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External reads of a whole-level AB slice visit

Clear reads no cell. Pair tests read the two width and two start columns.
Incidence reads the frame length and at most two counts in the current
bundle's bank. These bounds hold even for arbitrary contents of those
cells. The global-row prologue consists entirely of private operations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport IndexedStarts ShrinkABSliceTable SliceRAM
open scoped Fin.CommRing

variable {w m n rows first : ℕ} {data : ℕ → Prop}

open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (reads)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (wordStores)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM (appendEvents)

variable (I : Inputs) (pub : Fin 5 → Word w) (state : Word w) (ref : Memory w)
variable {t p : Fin 5 → Word w} (L : Layout t p rows m n first) (D : Describes I pub state ref t p rows first)

/-- The four physical input rectangles and the interval banks are the only
regions from which this part of the calendar may read. -/
structure ReadRegion (t p : Fin 5 → Word w) (rows m n first : ℕ) (data : ℕ → Prop) : Prop where
  columns : ∀ (i : Fin rows) (c : Fin 4) j, j < (if c.val < 2 then m else n) →
    data (((ShrinkABSliceTable.columns t p i.val) c).val+j)
  bank : ∀ x, first ≤ x → x < first+rows*capacity m n → data x

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Progress and footprints of the executed AB calendar

Each reset sequence advances the global bundle cursor and reads inside the
four input columns and the allocated bundle banks. These inputs suffice to
replay the full calendar. Applying the frame theorem to every compatible
initial memory shows that all emitted writes stay in the data region.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM SourceTransport ShrinkABSliceTable IndexedStarts

variable {w m n rows first : ℕ} {data : ℕ → Prop}
variable (I : Inputs) (pub : Fin 5 → Word w) (state : Word w) (ref : Memory w)
variable {t p : Fin 5 → Word w} (L : Layout t p rows m n first) (D : Describes I pub state ref t p rows first)

/-- The AB worker runs from cursor zero to the row count and all reads and writes in its report
log lie in the supplied data region. -/
def Guarded (rows cap : ℕ) (data : ℕ → Prop) (j : Stage m n) (mem : Memory w) (rs : List (Report w)) : Prop :=
  Source I pub state ref rows cap j mem rs ∧ SourceOnline.Progress (Fin.ofNat _ rows) 0 rs ∧
    Reads data (eventLog rs) ∧ Writes data (eventLog rs)

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Encode the owner placement as RAM words using the motif-major occurrence order and the
numerical packed-site order. -/
noncomputable abbrev physical (maps layout : Bool) :=
  encodedPlacement (w := w) (oldOrder X maps).entries.symm (packedOrder X).entries.symm (place X maps layout)

/-- The dense CD directory in memory maps each motif index to its old arc's absolute role-table
index. -/
abbrev Absolute (head : Word w) (mem : Memory w) :=
  MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber head mem

variable (maps : Bool) (p : Fin 4 → Word w)

/-- The input rectangles may lie on either side of the fresh owner column. -/
structure Areas : Prop where
  absoluteRoom : (p 0).val + (shrinkMotifOrder X).length ≤ 2^w
  roleRoom : (p 1).val + 4 * DemandRAM.absoluteCount X ≤ 2^w
  ownerRoom : (p 3).val + (oldOrder X maps).length ≤ 2^w
  absoluteApart : (p 0).val + (shrinkMotifOrder X).length ≤ (p 3).val ∨
    (p 3).val + (oldOrder X maps).length ≤ (p 0).val
  roleApart : (p 1).val + 4 * DemandRAM.absoluteCount X ≤ (p 3).val ∨
    (p 3).val + (oldOrder X maps).length ≤ (p 1).val
  radixFits : 6 < 2^w

/-- Complete physical owner column and the native trace which generated it. -/
structure Written (layout : Bool) (mem : Memory w) (rs : List (Report w)) : Prop where
  native : runSegment ((worker maps).table.instantiate w p).program (1+(code maps).length)
    (some 0) mem (List.replicate (oldOrder X maps).length []) = some rs
  owner (j : Fin (oldOrder X maps).length) :
    after mem (eventLog rs) ((p 3).val+j.val) = physical X maps layout (j.val : Word w)
  frame (addr : ℕ) (outside : addr < (p 3).val ∨ (p 3).val+(oldOrder X maps).length ≤ addr) :
    after mem (eventLog rs) addr = mem addr
  cursor : endState (some 0) rs = some ((oldOrder X maps).length : Word w)
  count : rs.length = (oldOrder X maps).length
  work : ∀ r ∈ rs, r.events.length = (code maps).length ∧ countProbes r.events = 3 ∧ choiceBits r.events = []
  charge : RAMBuckets.cost Report.probes rs = 4*(oldOrder X maps).length

end CompressorRecords.ShrinkResidentDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePublicGeometryPorts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

instance instDecidableEqPort (r : ℕ) : DecidableEq (Port r) := by
  letI : DecidableEq ProcessorPublic.Port := inferInstance
  infer_instance

end RAMTape.PublicGeometry.Physical

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSiteProcessorPorts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.LiveProgram.instAddPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instMulPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instOfNatPublicExpr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical port names shared by the live processor passes

The call loop reads the same fuel and cost stacks prepared by the parser and the same two
cut words just checked by the guard. Separate stacks hold the predecessor records, the
unconsumed incident vector, and the read-only slot count needed by the sorting pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteProcessorPorts
set_option synthInstance.maxSize 10000

open BurstRAM LiveProgram

variable {k : ℕ}

-- Give the finite sums explicit instances at this nesting depth.
instance instDecidableEqPort (r : ℕ) (expr : Fin k → PublicExpr) : DecidableEq (Port r expr) :=
  inferInstanceAs (DecidableEq (PublicOperandStartup.Port r expr ⊕ (SiteCutBank.Aux ⊕ SitePost.Port)))

end RAMTape.SiteProcessorPorts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ChainClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial tape time for deterministic replay of a full candidate history -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid
noncomputable section

variable {p r k : ℕ}

abbrev RowInput (p : ℕ) := Bits.Word × (Tally × State p) × Tally

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerDispatch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fused term scans in the guarded descriptor dispatcher

The term writes stay in a single strided row at each reset. A dispatch frame
outside those rows therefore remains ready through the exclusive motif count.
The closing guard transfers to the level calendar.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM TermRecordScan MotifGrid MotifBlocks MotifConversion MotifSelector Schedule
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {J D S : Type} [Fintype J] [Fintype D] [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {d n : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)

variable {m w workers M fuel : ℕ}
  (C : Catalog workers)
  (worker : Fin workers)
  (ports : Schedule.Ports w)
  (pub : Fin (C worker).params → BurstRAM.Word w)
  (L : Layout m d n w)
  (addr : Fin 4 → BurstRAM.Word w)
  (haddr : Addresses L addr)
  (demand : Fin m → D → ℕ)
  (hD : ∀ i e, demand i e ≤ M)
  (hcap : budget B d n w M ≤ fuel)
  (hstop : m < 2^w)
  (mem : Memory w)
  (hin : Inputs order L demand mem)
  (ready : Schedule.Ready C worker ports pub (m : BurstRAM.Word w) mem)
  (bits : List (List Bool))
  (rs : List (Report w))
  (size : bits.length = m)
  (run : runSegment (program B order supply addr) fuel (some 0) mem bits = some rs)

/-- Public operands of a catalog slot whose instruction table is the fixed
motif worker. The cast accounts for the slot's dependent arity. -/
noncomputable def catalogWords (passEq : C worker = motifPass B order n) : Fin (C worker).params → BurstRAM.Word w :=
  fun i => motifData B order supply w addr (i.cast (congrArg Schedule.Pass.params passEq))

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationScanTrace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native final-arc calls inside the compressed occurrence count

A trace retains the selector bit strings by level, the chronological native
calls that write the shared final arcs, and one private expansion string
per final site. The final shared assignment is decoded from the very same
native calls used in the trace. Distinct traces remain distinguishable
even when all their parameter exponents agree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel Compression CompressorRecords BurstRAM BurstRAM.PrivateRAM
open scoped Classical

variable {A : Type*} [CommRing A] {L : Type} [Fintype L] {κ : L → A}

section State

variable {a g w p r k : ℕ}
  (X : State a g)
  (M : Machine w p r k)
  (pc : Fin 10 → Fin p)
  (reg : Fin 2 ↪ Fin r)
  (base : Fin k)
  (done : Fin p)
  (he : M.entry = pc 0)
  (low : ℕ)
  (m : Memory w)
  (extra : ℕ)

def payloadBits (e : X.network.Edge) :
    X.network.Payload e ≃ (Fin (scanWidth X ((edgeOrder X).entries.symm e)) → Bool) := by
  rw [scanWidth, Equiv.apply_symm_apply]
  exact Equiv.refl _

end State

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkWidthFootprints
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probes of dense shrinking width, prefix, AB and absolute-ID workers

All bounds concern the chronological source events. For both scattered
payloads the rank and owner cells keep their original values throughout
the scan, so indirect writes stay in the two reserved rectangles.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkWidthFootprints

open BurstRAM PrimedStackRAM SourceTransport
open SlotFillFootprint (InColumn)
open scoped Fin.CommRing

variable {w : ℕ}

/-- A scan covers cursor ordinals from zero to the bound and confines all its external reads
and writes to their respective allowed regions. -/
abbrev Checked (N : ℕ) (rd wr : ℕ → Prop) (rs : List (Report w)) :=
  StageFrame.Scanned 0 N rs ∧ Reads rd (eventLog rs) ∧ Writes wr (eventLog rs)

open BundleWidthScatter

end CompressorRecords.ShrinkWidthFootprints

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyVisitAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Addresses accessed by the greedy record reader

Every forbidden operand is fetched in two reads, first from the pointer row
and then from the addressed cell. The search repeats those reads from the
same first pointer. At the end it reads the two header words and writes the
chosen value to the destination named in the header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport

open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (fetchOne)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (fetch)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (compareWord)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (scan)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (pass)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (passes)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (visitHead)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (visitTail)

variable {w : ℕ}

def AccessRun (s : Word w) (m : Memory w) (rd wr : ℕ → Prop)
    (ops : List (Op 8 0)) (regs out : Regs w 8) : Prop :=
  ∃ es, trace Fin.elim0 s ops regs m = some (es, out, m) ∧ Reads rd es ∧ Writes wr es

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshIncidenceWorkerSafety
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Per-call memory regions of refreshed incidence workers

The actual-slot worker reads the scratch directory, ROM or selected supplies
below the output incidence region. Its three writes are in the output
columns. The lane-zero base worker then uses one actual-output read and
three base-column writes inside that same region.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.IncidenceWorkerSafety

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry MotifConversion NewSlots Allocation SourceTransport

variable {w : ℕ}

def readPart (kind : Kind) (p : Public w) (m : Memory w) (i : W w) : List (Event w) :=
  let ticks := fun n => List.replicate n (Event.tick : Event w)
  let read := fun a : W w => Event.read a (m a.val)
  match kind with
  | .external => ticks 3 ++ [read (p 5+i)] ++ ticks 2 ++ [read (p 6+i)] ++ ticks 3
  | .expander =>
    let j := BinaryOp.mod.eval (BinaryOp.div.eval i (p 3)) (p 0)
    let e := j*p 1+p 4
    ticks 14 ++ [read (p 7+e)] ++ ticks 2 ++ [read (p 8+e)] ++ ticks 7 ++
      [read (p 9+(i*p 1+p 4))] ++ ticks 8
  | .padding => ticks 24

end CompressorRecords.PortRefresh.IncidenceWorkerSafety

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshWindowRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected native reports for the full expander-refresh window

At each chronological worker, the six input formulas read the previously
published counts and pointer bank. Its source program uses the same words
as the expander - refresh construction. Its stores are confined to the new
arrays, retaining the header for the next worker in the window.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM Compression Compression.DegreeRefresh Compression.Refresh
open PortRefresh PortRefresh.LevelRecipe PhaseRecipe BlockPlanner Schedule
open DescriptorSpace SourceTransport NewSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (X : State S.portExponent (S.portExponent + g))
abbrev portConnected := (S.port_bound.connected_and_pos S.port_order).1

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementResults
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Readback of the refresh placement and publication packets

The placement and metadata reports publish the selected directory, child
operands and traversal geometry. The final two windows add the term and
successor pointers while retaining the published words.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshPlacement

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule PhaseRecipe SourceOnline
open SelectedDirectoryHistory PairSimulation.TraversalRows SourceTransport
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : Word w) (positions blocks t cap : ℕ)
variable (f : B.Entry → R) (hf : B.IsSolution f) (X : State S.portExponent (S.portExponent + g))
variable (c : Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => (first) + S.steps
local notation "head" => levelStart L (cur)
local notation "nextHead" => levelStart L (cur + 1)
local notation "start" => tableBase L (cur) (4 : Fin 6)

/-- Exact frame of the singleton scan and its three metadata publications. -/
def OutsideMetadata (n x : ℕ) : Prop :=
  (x < start ∨ start + 3 * n ≤ x) ∧ (x < head + 15 ∨ head + 27 ≤ x) ∧
    x ≠ nextHead + 14 ∧ x ≠ nextHead + 27

end CompressorRecords.RefreshPlacement

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPrepareGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native refresh prefix before reading the selected term

The gather, bundle, offset and demand scans execute from the current graph
with empty choice tapes. They produce the numerical input to the motif
worker even when the caller has not selected a term.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshPrepare

open BurstRAM BlockPlanner Schedule DescriptorSpace Compression Compression.DegreeRefresh
open Compression.Refresh
open PortRefresh PortRefresh.Allocation PortRefresh.LevelRecipe SourceTransport SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent + g))

local notation "s₀" => RefreshBlockPlan.shape B

/-- The deterministic refresh prefix, consisting of the gather, bundle and offset scans
followed by one demand scan for each tie. -/
def stages : List (Stage s₀) := [.gather,.bundles,.offsets] ++ (List.finRange
    (s₀).ties).map Stage.demand

/-- Refresh stages after demand preparation, in the order of term selection, supply, expander
table rows, output slots and the base scan. -/
def rest : List (Stage s₀) := [.term,.supply] ++ (List.finRange ((s₀).ports *
    (s₀).dH)).map Stage.rom
    ++
  (List.finRange (s₀).degree).map Stage.slot ++ [.base]

theorem stages_rest : stages B ++ rest B = order s₀ := by
  simp only [stages,rest,order,List.append_assoc]

end CompressorRecords.RefreshPrepare

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two term-selection packets in the shrinking block calendar

The ordered packets correspond to the actual gather and selection visits
of the block planner. Each packet records the source program, complete
branch tapes, successor ordinals, and external read and write bounds.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermPackets

open BurstRAM BlockPlanner Compression ShrinkBlockInputs ShrinkInput PhaseRecipe SourceTransport
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps) (origin : Expr)

/-- The planned gather or selector visit at its position in the shrinking substep's term
window. -/
noncomputable def visit : Stage → Visit
  | .gather => (termVisits B i origin)[0]'(by rw [termVisits_length]; decide)
  | .select => (termVisits B i origin)[1]'(by rw [termVisits_length]; decide)

variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (s : X.ShrinkSelection B.shrink)

/-- The per-motif probe bound for a term packet, four for gathering or the term-reader bound
for two demands and eight supplies. -/
noncomputable def probeRate : Stage → ℕ
  | .gather => 4
  | .select => TermRecordScan.probesPerRow B.shrink 2 8

end CompressorRecords.ShrinkTermPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two shrinking term packets in the repeated online block

The gather occupies ordinal 20 of its shrinking substep, and the fused
term selector occupies ordinal 21. The stage occurrences retain the
original resetting instruction programs, physical operands, bit streams
and reports when placed into the global script.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkTermOnline

open BurstRAM BlockPlanner Compression Schedule DescriptorSpace ShrinkBlockInputs ShrinkTermPackets
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
local notation "F" => BlockProgram.geometry B
local notation "O" => BlockProgram.arena B i.val 0

/-- The header, greedy and bundle visits that precede term gathering within this shrinking
substep. -/
def prior := BlockHeaderPlan.substep F i.val (.shrink (a i) (b i)) ++
  GreedyLevelPlan.visits F i.val (a i) O ++ ShrinkBundlePlan.visits F i.val (a i) O

/-- The selected placement and later slice and slot visits following term selection in this
shrinking substep. -/
def remaining :=
  let prepared := ShrinkBlockInputs.beforeSlices B F i O
  SelectedPlan.visits (selectedInputs B F i O) (a i) ++ (BlockProgram.shrink B i).drop prepared.length

/-- Number the gather as the first term visit and the selector as the second. -/
def localIndex : Stage → Fin (termVisits B i O).length
  | .gather => ⟨0,by rw [termVisits_length]; decide⟩
  | .select => ⟨1,by rw [termVisits_length]; decide⟩

end CompressorRecords.ShrinkTermOnline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCanonicalNativeTapes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
abbrev connected := (S.port_bound.connected_and_pos S.port_order).1

end Refresh

end CompressorRecords.CanonicalWorker

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshSelectorLogs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact preparation, selector and suffix reports of the refresh calendar

Split the actual native source at its term ordinal. The prefix is the
preparation reported by the graph builder. The selector consumes the
canonical worker tapes. Every other stage reads an empty choice tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PhaseRecipe BlockPlanner Schedule
open DescriptorSpace PortRefresh PortRefresh.LevelRecipe PortRefresh.Allocation SourceTransport
open scoped Fin.CommRing

variable {w : ℕ}

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
local notation "sh" => RefreshBlockPlan.shape B

/-- Native stages strictly following the chosen refresh term. -/
def afterTerm : List (Stage sh) := [.supply] ++ (List.finRange ((sh).ports*(sh).dH)).map .rom ++
  (List.finRange (sh).degree).map .slot ++ [.base]

theorem stage_split : LevelRecipe.order sh = RefreshPrepare.stages B ++ .term :: afterTerm B := by
  simp only [RefreshPrepare.stages,afterTerm,LevelRecipe.order,List.append_assoc,List.cons_append,List.nil_append]

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedPayloadFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frames of the native groups used by the selected payload history

The old incidence bank remains readable during scalar publication,
scratch-array scans, and the final term/data header writes. Consecutive
group frames compose in the actual intermediate memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPayloadHistory

open BurstRAM Compression DescriptorSpace SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {L : Layout} {i : ℕ} {m n out : Memory w}

/-- The two regions shared with all previously emitted parser data. -/
structure InputFrame (L : Layout) (i : ℕ) (m out : Memory w) : Prop where
  earlier : ∀ x, levelsBase L ≤ x → x < levelStart L i → out x = m x
  graph : Agree (GraphCells L i) m out

end CompressorRecords.SelectedPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationWorkerRebase
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport of worker inputs across changes to scheduler memory -/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms NetworkKernel BurstRAM

variable {k : Type*} [Field k] {S : BlockSchedule k} {B : S.Templates}
  {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
  {a g b n w : ℕ} {X : State a g} {p : StatePass A X b n} {o : PassOrigin B f hf p}

/-- Run a worker from a new memory agreeing on the region containing its demand rows. -/
noncomputable def WorkerInput.rebase (I : WorkerInput o w) (m : Memory w) (lo : ℕ)
    (readable : ∀ i, lo ≤ (I.layout.source i).val)
    (agree : SourceTransport.Agree (lo ≤ ·) I.memory m) : WorkerInput o w :=
  { I with
    memory := m
    inputs := by
      intro i
      funext x
      obtain ⟨j, rfl⟩ := (grid o).demandOrder.entries.surjective x
      have h := congrFun (I.inputs i) ((grid o).demandOrder.entries j)
      rw [DemandPreparation.demandAt_address _ _ _ (I.layout.sourceFits i)] at h ⊢
      exact (congrArg Fin.val (agree _ ((readable i).trans (Nat.le_add_right ..)))).symm.trans h }

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermRowStart
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical row invariant at a compressor term selector

The fixed term table reads a demand row and writes its selected supply
coordinates. For any successful choice tape it preserves all demand
inputs, writes outside the scheduler frame, returns the next ordinal,
and satisfies the row-specific clock. The script recipe supplies its
actual bank from the current RAM.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM TermRecordScan MotifGrid MotifBlocks MotifConversion MotifSelector Schedule
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {J D S : Type} [Fintype J] [Fintype D] [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {d n : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)

theorem call_catalog {W : Schedule.Pass} (eq : W = motifPass B order n) {w : ℕ}
    (addr : Fin 4 → BurstRAM.Word w) (f : ℕ) (s : BurstRAM.Word w) (mem : Memory w) (bs : List Bool) :
    let G := (W.table.instantiate w (fun i => motifData B order supply w addr (i.cast (congrArg Schedule.Pass.params eq)))).program
    execute G f (G.start s) mem bs = execute (program B order supply addr) f ((program B order supply addr).start s) mem bs := by
  subst W
  rfl

open DescriptorSpace BlockPlanner SourceOnline SourceTransport

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationSelectorRow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Inverting the term selector of a valid physical online row

Each successful burst advances the term worker by one ordinal, including
bursts recovered from an arbitrary accepting path. The directory guard
therefore forces the exact motif count. The admitted term and its entire
list of burst choices are then recovered from the actual source execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms NetworkKernel BurstRAM
open CompressorRecords.Schedule CompressorRecords.Schedule.Online
open scoped Fin.CommRing

variable {k : Type*} [Field k] {S : BlockSchedule k} {B : S.Templates}
  {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
  {a g b n w : ℕ} {X : State a g} {pass : StatePass A X b n} {o : PassOrigin B f hf pass}

variable {d initial phases : ℕ} {C : Catalog d} {plan : Config C initial phases} {ports : Ports w}

theorem same_table {P T : Schedule.Pass} {w : ℕ} (x : Fin P.params → Word w) (y : Fin T.params → Word w)
    (hp : P = T) (hxy : ∀ j, x j = y (Fin.cast (congrArg Schedule.Pass.params hp) j)) :
    (⟨_,(P.table.instantiate w x).program⟩ : ProgramTable w) = ⟨_,(T.table.instantiate w y).program⟩ := by
  cases hp
  obtain rfl : x = y := funext hxy
  rfl

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationSelectorStart
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Entering the selected motif table in the actual block script

The directory's start, exclusive bound, and instantiated worker table
are read back from the current physical recipe. The same boundary
supplies the native selector cut at the current RAM and clock.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms NetworkKernel BurstRAM
open CompressorRecords.Schedule CompressorRecords.Schedule.Online DescriptorSpace BlockPlanner
open scoped Fin.CommRing

variable {k : Type*} [Field k] {S : BlockSchedule k} {B : S.Templates}
  {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
  {a g b n w : ℕ} {X : State a g} {p : StatePass A X b n} {o : PassOrigin B f hf p}

abbrev scriptPorts (script : Script) (base : Word w) := Workspace.ports (arity script.catalog) base

/-- Interface of the physical calendar occurrence used by the branch cut. -/
structure WorkerInput.SelectorBoundary (I : WorkerInput o w) (script : Script) (base : Word w)
    (m : Memory w) (cap : ℕ) (j : Fin script.size) where
  /-- The row-start witness for the live selector occurrence at the current script memory and
  instruction cap. -/
  entry : Run.RowStart script.plan (Workspace.ports (arity script.catalog) base) cap m
  phase : entry.phase = j
  worker : entry.worker = j
  fuel : entry.fuel = I.fuel
  table : RowStartTable entry = I.table
  start : Directory.start script.catalog (Workspace.ports (arity script.catalog) base)
    (rowInput script.plan (Workspace.ports (arity script.catalog) base) m entry.phase) = 0
  stop : (Directory.bound script.catalog (Workspace.ports (arity script.catalog) base)
    (rowInput script.plan (Workspace.ports (arity script.catalog) base) m entry.phase)).val = o.motifCount
  memory : Directory.prepared script.catalog (Workspace.ports (arity script.catalog) base)
    (rowInput script.plan (Workspace.ports (arity script.catalog) base) m entry.phase) = I.memory

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshSelectorInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The actual term-worker input at a refresh boundary

The native preparation fills one demand row for each old base and residual lane.
Its physical order and term addresses give the input of the local-history
selector before any of its term bits are read.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.RefreshSelector

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PairSimulation.LocalHistory
open PortRefresh PortRefresh.LevelRecipe SelectedTerms NewSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {A : Type*} [CommRing A] (f : B.Entry → A) (hf : B.IsSolution f)
variable {g w : ℕ} (X : State S.portExponent (S.portExponent+g))
local notation "O" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "n" => Fintype.card X.Base * 2^g
local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv S.portExponent) (splitWidths X)

theorem demand_order (i : Fin n) : (PairSimulation.LocalHistory.termRows O).demand i = demand ((DemandScan.blocks X).symm i) := rfl

end CompressorRecords.RefreshSelector

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkPublishedHeader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the shrinking term header from the tight block layout

The physical scalar and pointer publishers supply the eight kinds of
metadata used by the shrinking term launches. The first scratch table
lies beyond the header, so writes to the shrinking arena preserve every
one of these cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHeaderReads

open BurstRAM Compression DescriptorSpace ShrinkBlockInputs
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (s : X.ShrinkSelection B.shrink)
variable (T : IncidenceDirectory w) (base positions blocks iteration : ℕ)
/-- Index zero among the six level tables, whose published pointer gives the first shrinking
scratch address. -/
def firstTable : Fin (BlockProgram.layout B base positions blocks).shape.tables :=
  ⟨0,by change 0 < 6; decide⟩

end CompressorRecords.ShrinkHeaderReads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Accesses and guard progress of the two native resident-owner scans -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentDirectory

open BurstRAM Compression SourceTransport ResidentOwners PairSimulation.LocalHistory
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (maps : Bool) (p : Fin 4 → Word w)

/-- The two regions the owner scan may read, containing dense absolute CD identifiers and four
role words per absolute old arc. -/
def readable (x : ℕ) :=
  ((p 0).val ≤ x ∧ x < (p 0).val + (shrinkMotifOrder X).length) ∨
    ((p 1).val ≤ x ∧ x < (p 1).val + 4*DemandRAM.absoluteCount X)

/-- The owner column written by the scan, one word per motif occurrence in the chosen field or
map order. -/
def writable (x : ℕ) := (p 3).val ≤ x ∧ x < (p 3).val+(oldOrder X maps).length

end CompressorRecords.ShrinkResidentDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The twelve resident-directory visits in the installed compressor script

The old hidden and map directories each use an owner scan, a counter clear
and a guarded append. Six single-word publishers then install their heads
at offsets 30 through 35. The window starts after the 36 preceding visits
of the same shrinking substep.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe DescriptorSpace PrimedStackRAM SourceTransport
open ShrinkResidentRun ShrinkResidentLayout
open scoped Fin.CommRing

/-- Translate one resident stage into its scheduled worker, cursor bounds and operand
expressions for this plan. -/
def Stage.visit (P : Plan) : Stage → BlockPlanner.Visit
  | .owners maps => ResidentOwners.visit maps (ShrinkResidentsPlan.size P.chosen maps) P.absoluteCD
      (SelectedPlan.roleBase P.chosen) (SelectedPlan.layout P.chosen) (ShrinkResidentsPlan.owner P.chosen P.first maps)
  | .clear maps => ops SliceRAM.clearOps 0 (.lit 0) P.chosen.newSites (fun _ => ShrinkResidentsPlan.counts P.chosen P.first maps)
  | .append maps => ops collectPreimage 3 (.lit 0) (ShrinkResidentsPlan.size P.chosen maps)
      (ShrinkResidentsPlan.bank P.chosen P.first P.exponent maps)
  | .header i => ShrinkResidentsPlan.headerVisit P.chosen P.first P.oldLevel i

/-- The ordered block-planner visits that execute both resident directory builds and publish
their heads using the plan's inputs. -/
def Plan.visits (P : Plan) := ShrinkResidentsPlan.visits P.chosen P.first P.oldLevel P.absoluteCD P.exponent

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

/-- Recover the resident plan for a particular block substep from its selected inputs, old
level, directory arena, absolute CD table and old degree exponent. -/
def plan : Plan :=
  let F := BlockProgram.geometry B
  let origin := BlockProgram.arena B i.val 0
  ⟨ShrinkBlockInputs.selectedInputs B F i origin,BlockProgram.arena B i.val 5,LevelFields.atLevel i.val,
    ShrinkBundlePlan.absoluteCD i.val (ShrinkBlockInputs.a i) origin,ShrinkBlockInputs.a i⟩

/-- The portion of this shrinking substep preceding its resident-directory window, comprising
the first 36 visits. -/
def prior := ShrinkBlockInputs.beforeSlices B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0)

theorem tail_exists : ∃ tail, BlockProgram.shrink B i = prior B i ++ (plan B i).visits ++ tail := by
  unfold BlockProgram.shrink
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

variable {w : ℕ}

/-- Concrete resident workspace, header address, source pointers and layout choice used to
instantiate the planned scans at a given word width. -/
structure Values (w : ℕ) where
  /-- The concrete layout of both resident directories, determining their table addresses and
  scan sizes. -/
  layout : ShrinkResidentLayout.Layout
  /-- Address of the old level header receiving the six resident directory pointers. -/
  level : ℕ
  /-- Machine-word pointer to the dense absolute CD identifiers, one per motif. -/
  absolute : Word w
  /-- Machine-word pointer to the four-word role records indexed by absolute old arc. -/
  role : Word w
  /-- The Boolean shrink layout used to select the resident's packed role when writing owners. -/
  side : Bool

/-- Exclusive cursor bound for this stage, the occurrence count for owners and appends, the
site count for clearing, or one for a head publication. -/
def Stage.limit (D : Values w) : Stage → ℕ
  | .owners maps | .append maps => D.layout.size maps
  | .clear _ => D.layout.sites
  | .header _ => 1

/-- Private fuel allowed for one worker call of this stage, determined by its native owner,
clear, append or publication code. -/
def Stage.fuel : Stage → ℕ
  | .owners maps => 1+(ResidentOwners.code maps).length
  | .clear _ => 8
  | .append _ => 23
  | .header _ => 7

/-- Concrete public operand vector for the stage's worker, using the instantiated directory
addresses, source pointers and selected layout. -/
def Stage.bank (P : Plan) (D : Values w) : (j : Stage) → Fin (Stage.visit P j).worker.params → Word w
  | .owners maps => ![D.absolute,D.role,(D.side.toNat : Word w),(D.layout.owner maps : Word w)]
  | .clear maps => fun _ => (D.layout.counts maps : Word w)
  | .append maps => D.layout.params P.exponent maps w
  | .header j => ShrinkResidentsPlan.headerBank D.level D.layout w j

/-- The planned operands evaluate in the current public words, state and memory to the concrete
resident layout, header address, source pointers and selected side. -/
structure OperandValues (P : Plan) (D : Values w) (pub : Fin 5 → Word w) (st : Word w) (mem : Memory w) : Prop where
  ready : ShrinkResidentsPlan.Ready P.chosen P.first pub st mem D.layout
  oldLevel : P.oldLevel.eval pub st mem = (D.level : Word w)
  absolute : P.absoluteCD.eval pub st mem = D.absolute
  role : (SelectedPlan.roleBase P.chosen).eval pub st mem = D.role
  side : (SelectedPlan.layout P.chosen).eval pub st mem = (D.side.toNat : Word w)

/-- The only loaded expressions needed for all twelve visits. -/
structure OperandReads (P : Plan) (data : ℕ → Prop) (pub : Fin 5 → Word w) (st : Word w) (mem : Memory w) : Prop where
  sites : P.chosen.newSites.ReadsFrom data pub st mem
  motifs : P.chosen.motifs.ReadsFrom data pub st mem
  first : P.first.ReadsFrom data pub st mem
  role : (SelectedPlan.roleBase P.chosen).ReadsFrom data pub st mem
  layout : (SelectedPlan.layout P.chosen).ReadsFrom data pub st mem
  absolute : P.absoluteCD.ReadsFrom data pub st mem
  level : P.oldLevel.ReadsFrom data pub st mem

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorResidentNativeWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Chronological native source walk of the resident directories -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe SourceTransport SourceOnline
open ShrinkResidentRun ShrinkResidentLayout
open scoped Fin.CommRing

variable {w : ℕ}

/-- Addresses the resident group may write, comprising its allocated array interval and header
offsets 30 through 35. -/
def Mutable (D : Values w) (x : ℕ) : Prop :=
  (D.layout.first ≤ x ∧ x < D.layout.endAddr) ∨ (D.level+30 ≤ x ∧ x < D.level+36)

/-- The chosen resident stage runs from cursor zero, reaches its limit, reads above the lower
bound, and writes only within its mutable region. -/
structure Native (P : Plan) (D : Values w) (low : ℕ) (j : Stage) (m : Memory w) (rs : List (Report w)) : Prop where
  run : let M := ((j.visit P).worker.table.instantiate w (j.bank P D)).program
    runSegment M j.fuel (some 0) m (List.replicate (j.limit D) []) = some rs
  progress : Progress (j.limit D : Word w) 0 rs
  read : Reads (low ≤ ·) (eventLog rs)
  write : Writes (Mutable D) (eventLog rs)

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorResidentPhysicalFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Persistent inputs and succeeding level fields after the resident group

The six publications target offsets 30 through 35. The data workers
target only table five. The current scalar inputs, both sets of incidence
heads, all six old table heads, and all of table zero retain their values.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner DescriptorSpace SourceTransport
open ShrinkResidentLayout
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
variable (base : Word w) (positions blocks : ℕ)
local notation "A" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (Schedule.arity (BlockPlanner.Script.catalog A)) base

/-- The resident group preserves the row and pitch words, old header fields outside its six
publications, incidence and table heads, table zero, and all addresses from the next level
onward. -/
structure PhysicalFrame (old : Fin (L).levels) (m out : Memory w) : Prop where
  rows : out (pt).rows.val = m (pt).rows.val
  pitch : out ((pt).directory-1).val = m ((pt).directory-1).val
  scalar (j : ℕ) (low : j < 30) : out (levelStart L old+j) = m (levelStart L old+j)
  higher (j : ℕ) (lo : 36 ≤ j) (hi : j < 66) : out (levelStart L old+j) = m (levelStart L old+j)
  incidence (c : Fin 6) : out (incidenceHead L old c) = m (incidenceHead L old c)
  tables (a : Fin 6) : out (tableHead L old a) = m (tableHead L old a)
  tableZero (x : ℕ) (lo : tableBase L old (0 : Fin 6) ≤ x)
    (hi : x < tableBase L old (0 : Fin 6)+tableWords L) : out x = m x
  next (x : ℕ) (lo : levelStart L (old.val+1) ≤ x) : out x = m x

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorResidentGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical table capacity for the shrinking resident group

The old absolute and role arrays are bounded by table zero and the two
resident directories are bounded by table five. A fitted block workspace
therefore supplies the required disjoint ranges and represents the selected
score cell without word truncation.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe DescriptorSpace
open ShrinkResidentRun ShrinkResidentLayout
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
variable (base : Word w) (positions blocks : ℕ)

/-- Word address of the old absolute-identifier array immediately following the gathered motif
words. -/
abbrev absoluteWord {a g w : ℕ} (Y : State a (packingLaneBits a g)) (start : ℕ) : Word w :=
  let Z := ShrinkInput.plan Y start
  ((Z.gathered + Z.B*Z.Q : ℕ) : Word w)

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotOperandFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reads of the twenty-two shrinking slot planners

All level-dependent counts and column heads are computed arithmetically
from the seven inputs to the sorted-slot passes. The remaining reads come
from the chosen layout, the split-width head, and the six destination heads.
These are footprints of the planner operands in their entry memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan.Scheduled

open BurstRAM PhaseRecipe

variable {w : ℕ}

/-- All expressions from the surrounding block that can supply a slot planner. -/
structure Roots (P : Plan) (data : ℕ → Prop) (pub : Fin 5 → Word w) (state : Word w) (m : Memory w) : Prop where
  bases : P.input.bases.ReadsFrom data pub state m
  lanes : P.input.lanes.ReadsFrom data pub state m
  oldArc : P.input.oldArc.ReadsFrom data pub state m
  role : P.input.role.ReadsFrom data pub state m
  subdivisions : P.input.subdivisions.ReadsFrom data pub state m
  nextSite : P.input.nextSite.ReadsFrom data pub state m
  scratch : P.input.scratch.ReadsFrom data pub state m
  chosen : P.layout.ReadsFrom data pub state m
  split : P.split.ReadsFrom data pub state m
  columns : ∀ c, (LevelFields.incidence P.space (P.step+1) c).ReadsFrom data pub state m

end CompressorRecords.ShrinkSlotPlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotWindow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected slot program's exact ordinal interval in the full block -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkSlotCalendar

open BlockPlanner Compression ShrinkSlotPlan.Scheduled

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

/-- The fixed descriptor shape for placing this substep's slot calendar in the complete block
program. -/
abbrev space := BlockProgram.geometry B
/-- Address expression for the first scratch table in this shrinking substep. -/
abbrev origin := BlockProgram.arena B i.val 0
/-- The selected-placement input expressions at this substep's scratch origin, including the
source of its layout bit. -/
abbrev selected := ShrinkBlockInputs.selectedInputs B (space B) i (origin B i)

/-- The slot plan instantiated for this block, reading the selected layout and surviving widths
and using the reserved slot arena to build the next level. -/
def plan : Plan :=
  ⟨ShrinkBlockInputs.slotTemplate i,
   ShrinkBlockInputs.slotInputs B (space B) i (origin B i) (BlockProgram.arena B i.val 3),
   SelectedPlan.layout (selected B i),BlockProgram.arena B i.val 2,space B,i.val⟩

end CompressorRecords.ShrinkSlotCalendar

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Checked online packets for a shrinking slot window

The twenty-two source scans retain their global catalog indices, public
banks, tapes and reports. Each report advances its cursor to the next
ordinal and all exclusive stops fit the allocated word. The fixed worker
instruction bound is 49 before adding the online dispatch overhead.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPackets

open BurstRAM BlockPlanner DescriptorSpace Schedule SlotLevel ShrinkSlots ShrinkSlotPlan.Scheduled
open scoped Fin.CommRing

variable {A : Script} (P : Plan) (W : Window A (order.map (Stage.visit P)))

/-- Map a scheduled slot-stage index through its script window to the global catalog index. -/
def index (i : Fin order.length) : Fin A.size := W.index (Fin.cast (List.length_map (Stage.visit P)).symm i)

end CompressorRecords.ShrinkSlotPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotBoundary
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Control and header addresses protected during a shrinking slot window -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM BlockPlanner DescriptorSpace Schedule
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : DescriptorSpace.Layout) (base : Word w)
local notation "pt" => Workspace.ports (Schedule.arity A.catalog) base
local notation "H" => levelStart L 0
local notation "pitchCell" => Fin.val (Schedule.Ports.directory pt-1)

/-- Numeric layout evidence for a single repeated shrinking block. The
two headers and the selected score cell are read by the actual planners. -/
structure Boundary (t step role slotStart slotEnd copyStart score : ℕ) : Prop where
  arity : Schedule.arity A.catalog = L.shape.arity
  baseValue : base.val = L.base
  fits : H < 2^w
  blockRoom : A.initial.length+(t+1)*A.block.length ≤ directoryRows L
  rowsBefore : (pt).rows.val < H
  pitchBefore : pitchCell < H
  roleHigh : H ≤ role
  roleBefore : role ≤ slotStart
  oldBefore : levelStart L (A.levelsPerBlock*t+step)+66 ≤ slotStart
  slotBefore : slotEnd ≤ levelStart L (A.levelsPerBlock*t+(step+1))
  headerBefore : levelStart L (A.levelsPerBlock*t+(step+1))+66 ≤ copyStart
  scoreHigh : H ≤ score
  scoreBefore : score < slotStart
  oldFits : levelStart L (A.levelsPerBlock*t+step)+66 ≤ 2^w
  nextFits : levelStart L (A.levelsPerBlock*t+(step+1))+66 ≤ 2^w

end CompressorRecords.ShrinkSlotCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotLaunch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The runtime operand bank of a globally indexed shrinking slot visit -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPackets

open BurstRAM BlockPlanner DescriptorSpace PhaseRecipe SourceTransport Schedule
open SlotLevel ShrinkSlotPlan.Scheduled
open scoped Fin.CommRing

variable {A : Script} {w : ℕ} (P : Plan) (W : Window A (order.map (Stage.visit P)))
variable {bases lanes : ℕ} {h : Heads} {chosen : Bool} {splitHead : ℕ} {dest : IncidenceDirectory w}
variable {pub : Fin 5 → Word w} {state : Word w} {m : Memory w}

/-- The live roots of a selected slot plan. The arithmetic for the 22
different banks and limits is determined by these shared entry values. -/
structure Values (P : Plan) (bases lanes : ℕ) (h : Heads) (chosen : Bool) (splitHead : ℕ)
    (dest : IncidenceDirectory w) (pub : Fin 5 → Word w) (state : Word w) (m : Memory w) : Prop where
  input : SlotLevel.Recipe.Reads P.input pub state m bases lanes h
  layout : P.layout.eval pub state m = (chosen.toNat : Word w)
  split : P.split.eval pub state m = (splitHead : Word w)
  columns : ∀ c, (LevelFields.incidence P.space (P.step+1) c).eval pub state m = dest.column c

structure Frame (v : BlockPlanner.Visit) (data : ℕ → Prop) (pub : Fin 5 → Word w)
    (state : Word w) (m : Memory w) (stop : Word w) (bank : Fin v.worker.params → Word w) : Prop where
  initial : v.initial.eval pub state m = 0
  limit : v.stop.eval pub state m = stop
  param (i) : (v.params i).eval pub state m = bank i
  initialReads : v.initial.ReadsFrom data pub state m
  limitReads : v.stop.ReadsFrom data pub state m
  paramReads (i) : (v.params i).ReadsFrom data pub state m

end CompressorRecords.ShrinkSlotPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSurvivingPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four surviving-width packets in a shrinking block

Each role's native worker reads the chosen bit at the common score address,
the absolute arc ID and the two term words. It writes the balanced subdivision
width and its interval references in table two. The four chronological packets
retain the original reports and start in the memory produced by the AB scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SurvivingPackets

open BurstRAM Compression PhaseRecipe BlockPlanner DescriptorSpace Schedule SourceTransport
open ShrinkSliceSweep ShrinkBlockInputs SurvivingNative
open scoped Fin.CommRing

/-- One more than the length of the native surviving-width instruction list, allowing the final
return. -/
abbrev workerFuel := 1+SurvivingNative.ops.length

end CompressorRecords.SurvivingPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCompleteShrinkRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform traffic of a complete admitted shrinking branch

The source trace includes the relocated greedy program, all dense rank and width
scans, the admitted motif calls, chosen scores, roles and preimages, and the
physical surviving-width and slot outputs. The coefficients precede the state
and its term choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open BurstRAM Compression Compression.PackingData Compression.ShrinkMotif
open ShrinkBranch

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (positions_eq)

/-- Fixed deterministic clocks and the supplied admission clock. -/
def completeCap (a termCap : ℕ) :=
  max (max (max 66 (20+9*ShrinkRankSpace.cap a)) (CatalogRates.greedyShrinkCap (2 ^ a)))
    (max (ShrinkSliceSweep.SurvivingNative.ops.length+1) termCap)

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkPrefixCharge
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Traffic of the first thirty-six scheduled shrinking rows

The three header reports have a fixed charge. The greedy, placement,
bundle, term, and chosen-geometry workers use a bounded number of calls
and probes per old position. For the installed geometry group the two
score cursor conventions give the same events and number of calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledPrefix

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe Schedule SourceOnline Compression
open BlockHeaderRun ShrinkBlockInputs ScheduledRates ScheduledTrace
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps) {g w : ℕ}
variable (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X) (tape : List Bool)
variable (base : Word w) (positions blocks : ℕ) (old new : ℕ) (raw : Memory w)
/-- Bound on one header report's event count plus the final instruction, used for private fuel. -/
def fixedHeaderCap := headerCap (BlockProgram.geometry B) (.shrink (a i) (b i))

end CompressorRecords.ShrinkScheduledPrefix

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledCharges
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tapes and traffic of the three shrinking output windows

The native AB, surviving-width, ordered-slot and canonical-copy reports all
consume empty tapes. We count the calls of each scan and include the actual
copy reports in the bound per incoming wire position. The same statements
hold for the packet choices whenever the packets replay these reports.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledCharges

open BurstRAM Compression ShrinkBlockInputs ShrinkOutput ShrinkSliceSweep
open SlotLevel ShrinkSlots ShrinkSlotPlan.Scheduled
open scoped Classical Fin.CommRing

/-- Incoming positions pay for the AB and width rectangles, and for the
ordered-slot scans and their physical transfers. All three rates depend
only on the fixed degrees and the subdivisions of the template. -/
def rate (a b : ℕ) :=
  let d := 2^a
  let q := ShrinkBundlePlan.cap a
  let t := ShrinkBundlePlan.thickCount a
  let u := ShrinkLevelSpace.subdivisionSum a b
  let s : Shape := ⟨1,1,1,d,Shrink.colors a,Compression.ShrinkMotif.subdivisions d (Shrink.colors a) (2^b),2^b⟩
  d*(2*(t+q)+16*(t*q)) + 18*(d*q)*u + ScheduledRates.slotRate s

end CompressorRecords.ShrinkScheduledCharges

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputCharges
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source traffic of the four post-selection shrinking windows

The directory, AB, surviving-role and ordered-slot packets all use empty
choice tapes. Their combined call count depends only on the incoming shape
and fixed degrees. The cost includes copying the six actual incidence columns
into the next level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScheduledShrink

open BurstRAM Compression ShrinkBlockInputs BlockPlanner DescriptorSpace SourceOnline
open SlotLevel ShrinkSlots ShrinkSlotPlan.Scheduled ShrinkOutput ShrinkScheduledCharges
open scoped Classical Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (positions_eq)

/-- Calls plus external probes per incoming position for Parts 5–8. -/
def outputRate (a b : ℕ) := 102*(2^a+1)+ShrinkScheduledCharges.rate a b

end CompressorRecords.ScheduledShrink

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ReplayProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the full deterministic descriptor interpreter on binary inputs -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid StackInterpreter
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (finish)
noncomputable section

variable {p r k : ℕ}

def output (s : State p) : Option WriteBytes :=
  match s.1.1.val with
  | .accepted => some s.2.1.2
  | _ => none

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.VPVNP_PairTerminalGatherGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Terminal site arguments from the shared final-arc array

The physical source of each outgoing field is its own port. Incoming fields
follow the actual inverse slot permutation. Both copies of a loop therefore
use the same shared payload, at their separate positions in the root argument.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TerminalGatherGeometry

open BurstRAM BurstRAM.PrivateRAM Compression CompressorRecords LocalHistory
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (actualWidth)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (payloadBits)

variable {a g w : ℕ} (X : State a g)

/-- The same equivalence used by the final scan phase of the history. -/
noncomputable def payload := FinalBits.payloads (TerminalPrefix.width X) X.network (number X) (payloadBits X)

/-- The local half-wire assignment at a final site induced by splitting the shared bit string
into the terminal arc payloads. -/
noncomputable def half (f : Fin (∑ i, TerminalPrefix.width X i) → Bool) (v : X.network.Site) :=
  WireTensor.edgeAssignment X.network.src X.network.dst (payload X f) v

theorem scan_width (e : X.network.Edge) :
    TerminalPrefix.width X (number X e) = actualWidth X e :=
  congrArg (actualWidth X) ((edgeOrder X).entries.apply_symm_apply e)

end PairSimulation.TerminalGatherGeometry

end VPVNP
end Computability
end OAI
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

abbrev reg : Regime RowIndex := ⟨size,send,Dom.base _⟩

end
end OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryOperand
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a selected child packet length directly from the execution log -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget
open DescriptorSpace PairSimulation LocalHistory TraversalRows TraversalRoles
open scoped Fin.CommRing
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

abbrev Q := (LogQuery × Tally) × Tally

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.VPVNP_PairRefreshHalfDecoder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Decode a half-wire assignment in outgoing slot order followed by incoming slot order, using
the state's payload widths. -/
noncomputable def reader := LocalHistory.half X.network u (outgoingOrder X u) (incomingOrder X u) (statePayload X)

end PairSimulation.RefreshHalfDecoder

end VPVNP
end Computability
end OAI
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

abbrev regime_p1 : Regime RefreshQuery := ⟨size,send,Dom.base _⟩

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkRoleHandoff
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hosted operand handoffs from the traversal-level locator

The child header reader needs the popped node and the old level's directory
fields. Shrink and refresh share this two-copy entry sequence. The hidden
shrink-field reader additionally needs the selected owner and the private
buffer in which it stores absorbed fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.VertexLevel

open BurstRAM BurstRAM.PrivateRAM NodeArguments.ChildScan
open scoped Fin.CommRing

variable {w p r : ℕ}

set_option synthInstance.maxSize 10000

@[irreducible] noncomputable def scalarPorts : ℕ := Fintype.card LeafStartup.ScalarPort

end PairSimulation.VertexLevel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LaneValidator
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A polynomial tape computation for the formula layer's local validator -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open Algorithms.SubexponentialSAT IntegerMultiplication Code FormulaRanks SyntaxProgram
open NearSquareRoot NearSquareRoot.Benes VPVNP Compression PackedSwitches
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (Context)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (formulaContext)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck (obs)
open scoped Classical
noncomputable section

variable {n g r : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^(g+r)) (wd : SAT.WidthAtMost 3 F)
    (v : BitWord g) (input output : Fin (2^(r+2)) → Bool)

def query : LaneQuery :=
  ((formulaContext (g+r) F,obs (g:=g) input output),laneBytes v,tally (r+2))

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.VPVNP_PairSelectedKernelReaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Agreement holds for all choices of the local profile, including the
next pass selected by each possible continuation. -/
def ReaderOrigins {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (K : E.MapWitnesses f) (r : ExecutionReaders E K) (origins : PassOrigins B f hf E) : Prop :=
  match E with
  | .done _ => True
  | .more _ tail => (∀ i, r.1.termParsers i = originReader B f hf origins.1 i) ∧
      ∀ i, ReaderOrigins (tail i) (K.2 i) (r.2 i) (origins.2 i)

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

variable {l d : ℕ} {μ : ℝ}

abbrev ProcedureMatch {P : Procedure R a b l d μ} {K : P.MapWitnesses f}
    (r : ProcedureReaders P K) (o : ProcedureOrigins B f hf P) :=
  ∀ g n h X, ReaderOrigins B f hf (P.run g n h X) _ (r g n h X) (o g n h X)

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkResult
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def limited (q : Option Store) := clip (cap,advance visit ctx q)

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryForest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Following a chronological branch through the factor expansion -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords NetworkKernel PairSimulation LocalHistory
open NodeArguments TreeDecode WitnessWalk
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (castParsers)
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist : ℕ} (order : B.Entry ≃ Fin hist) {f : B.Entry → R} {hf : B.IsSolution f}
    (visit : Visit VisitContext) (ctx : VisitContext)

def pullJob {N M : _root_.OAI.Computability.VPVNP.NetworkKernel.Network} (e : N=M) (job : SiteJobs M) : SiteJobs N := by cases e; exact job

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.VPVNP_PairRefreshTraversalValue
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Evaluation of the local refresh action

The old physical node is the unique preimage of the promoted site. The product
of the scalar labels emitted by the native local visit is the selected dyadic
refresh kernel over every specialization of the common parameter equations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TraversalPlan

open Compression Compression.Refresh Compression.DegreeRefresh NetworkKernel
open PairSimulation MotifConversion RefreshMapOperands

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  {hist g : ℕ} (order : B.Entry ≃ Fin hist) (X : State S.portExponent (S.portExponent + g))
  (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
  (v : (X.Base × BitWord g) × Fin (2 ^ S.portExponent))

local notation "port" => bitWordFinEquiv S.portExponent

theorem old_place : promotedSites v = place X (oldSite X v) := by
  change ((v.1.1, v.2), v.1.2) = refreshPositions port (v.1.1,
    splitBitWord S.portExponent g ((splitBitWord S.portExponent g).symm ((port).symm v.2, v.1.2)))
  rw [AddEquiv.apply_symm_apply, refreshPositions_apply, Equiv.apply_symm_apply]

end CompressorRecords.PortRefresh.TraversalPlan

end VPVNP
end Computability
end OAI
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

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates) (hist : ℕ)

abbrev reg := (⟨size,send,Dom.base _⟩ : Strip.Regime PrivateQuery)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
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

def clipAll {m : ℕ} (x : Tally × List S) :=
  List.ofFn fun j : Fin m => clip (x.1,wordAt j.val x.2)

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LocalDegrees
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Template degree in a single terminal parser -/

namespace OAI.Computability.MultitapeWeakETH.FactorizedCompression

open VPVNP Compression PairSimulation.LocalHistory NetworkKernel CompressorRecords
open scoped Classical
noncomputable section

variable {R : Type} [Field R] {I : Type} [Fintype I] {f : I → R}

def KernelDegrees {N Y : _root_.OAI.Computability.VPVNP.NetworkKernel.Network} : (c : TermChain R N Y) → ChainParsers f c → Prop
  | .done _, _ => True
  | .more _ rec tail, r =>
    (∀ v a b p, (∑ l, (r.1.witness v a b).exponents p l) ≤ ∑ j, (rec v).degree j) ∧
    KernelDegrees tail r.2

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (castParsers)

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

variable {R : Type} [CommRing R] {m : ℕ} (basis : Module.Basis (Fin m) ℤ R)

abbrev FoldState := Tally × Rep

def foldStep (op : Combine) (x : FoldState × Rep) : FoldState :=
  (x.1.1,op (x.1.1,x.1.2,x.2))

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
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

abbrev leafReg : Regime CountQuery := ⟨size,send,Dom.base _⟩
abbrev volumeReg : Regime Tally := ⟨size,send,Dom.base _⟩

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparsePreparation
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executable threshold selection and normalization for variable-count sparsification -/

namespace OAI.Computability.MultitapeWeakETH.SparsePreparation

open IntegerMultiplication Code Bits Strip Staff Carry StackInterpreter BitInterpreter
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open scoped Classical
noncomputable section

attribute [local irreducible] SubexpNormalizationProgram.program

def readBack {r s l : ℕ} (P : BitProgram.Program r s l) (port : Fin s) (K D : ℕ) (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) :=
  get port (BitInterpreter.run P (clockWord K D w,initial_image P w)).2

end
end OAI.Computability.MultitapeWeakETH.SparsePreparation
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseNode
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def seed (q : Request) : SparseDFSProgram.Data :=
  ⟨fun _ => false,fun i => if i=265 then q.2 else if i=259 then q.1 else if i=257 then [false] else []⟩

def selectFuelAt (C : ℕ) (q : Request) :=
  tally (C*(q.2.length+q.1.length+1)^4+2)

def selected (C : ℕ) (q : Request) := call (selectCurrent 3) 256 (selectFuelAt C q,stateImage (seed q))

end
end OAI.Computability.MultitapeWeakETH.SparsePreparation
end


