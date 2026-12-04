-- Prove2me | Definitions.hex_6b.hex_98.Def_OAIQ684E003
-- name    : OAIQ684E003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T17:39:11.623356+00:00
-- url     : https://prove2.me/theorems/6b98d529-a410-5baa-8533-06f772cdbbd5
-- title:
--   Definitions bundle OAIQ684E003 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1163 declarations of OpenAI's Lean: 740 definitions, 26 inductive types or structures, 6 instances and 391 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Brief.times`, `OAI.Computability.IntegerMultiplication.Carry.Figure`, `OAI.Computability.IntegerMultiplication.Carry.Two`, `OAI.Computability.IntegerMultiplication.Carry.Wstep`, `OAI.Computability.IntegerMultiplication.Carry.Xstep`, `OAI.Computability.IntegerMultiplication.Carry.born`, `OAI.Computability.IntegerMultiplication.Carry.borrow_`, `OAI.Computability.IntegerMultiplication.Carry.brood`, `OAI.Computability.IntegerMultiplication.Carry.count`, `OAI.Computability.IntegerMultiplication.Carry.cut`, `OAI.Computability.IntegerMultiplication.Carry.dec_`, `OAI.Computability.IntegerMultiplication.Carry.divide`, `OAI.Computability.IntegerMultiplication.Carry.end_`, `OAI.Computability.IntegerMultiplication.Carry.exam`, `OAI.Computability.IntegerMultiplication.Carry.fires`, `OAI.Computability.IntegerMultiplication.Carry.flash`, `OAI.Computability.IntegerMultiplication.Carry.guess`, `OAI.Computability.IntegerMultiplication.Carry.half`, `OAI.Computability.IntegerMultiplication.Carry.initial`, `OAI.Computability.IntegerMultiplication.Carry.light`, `OAI.Computability.IntegerMultiplication.Carry.lt_`, `OAI.Computability.IntegerMultiplication.Carry.nat_div`, `OAI.Computability.IntegerMultiplication.Carry.quest`, `OAI.Computability.IntegerMultiplication.Carry.rain`, `OAI.Computability.IntegerMultiplication.Carry.rescue`, `OAI.Computability.IntegerMultiplication.Carry.school`, `OAI.Computability.IntegerMultiplication.Carry.sub0`, `OAI.Computability.IntegerMultiplication.Carry.swell`, `OAI.Computability.IntegerMultiplication.Carry.tack`, `OAI.Computability.IntegerMultiplication.Carry.times0`, `OAI.Computability.IntegerMultiplication.Carry.twice_`, `OAI.Computability.IntegerMultiplication.Code.Iter.act`, `OAI.Computability.IntegerMultiplication.Code.Iter.lineup`, `OAI.Computability.IntegerMultiplication.Code.Iter.pick`, `OAI.Computability.IntegerMultiplication.Code.Task.listBody`, `OAI.Computability.IntegerMultiplication.Code.Task.node`, `OAI.Computability.IntegerMultiplication.Grid.borrow`, `OAI.Computability.IntegerMultiplication.Grid.minusMax`, `OAI.Computability.IntegerMultiplication.Grid.plus`, `OAI.Computability.IntegerMultiplication.Grid.signX` and 726 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `IntegerMultiplication_Brief_Mantissa`, `IntegerMultiplication_Carry_Accum`, `IntegerMultiplication_Carry_Figure`, `IntegerMultiplication_Carry_Many`, `IntegerMultiplication_Carry_Remainder`, `IntegerMultiplication_Carry_Shrink`, `IntegerMultiplication_Carry_Small`, `IntegerMultiplication_Carry_Square`, `IntegerMultiplication_Carry_Wide`, `IntegerMultiplication_Code_Children`, `IntegerMultiplication_Code_Chunk`, `IntegerMultiplication_Code_Finite`, `IntegerMultiplication_Code_Iter`, `IntegerMultiplication_Code_Loop`, `IntegerMultiplication_Code_Pace`, `IntegerMultiplication_Code_Padding`, `IntegerMultiplication_Code_Task`, `IntegerMultiplication_Grid_Signs`, `IntegerMultiplication_Grid_Tax`, `IntegerMultiplication_Interface`, `IntegerMultiplication_Prog_Compile`, `IntegerMultiplication_Staff_Nat`, `IntegerMultiplication_Staff_Tabs`, `IntegerMultiplication_Strip_Cars`, `IntegerMultiplication_Strip_Dims`, `IntegerMultiplication_Strip_Header`, `IntegerMultiplication_Strip_Room`, `MultitapeWeakETH_AddressProgram`, `MultitapeWeakETH_BitInterpreter`, `MultitapeWeakETH_CNFNetwork`, `MultitapeWeakETH_CNFVolume`, `MultitapeWeakETH_CallProgram`, `MultitapeWeakETH_CyclicKeys`, `MultitapeWeakETH_DispatchProgram`, `MultitapeWeakETH_EndpointProgram`, `MultitapeWeakETH_FormulaLanes`, `MultitapeWeakETH_FormulaSwitchProgram`, `MultitapeWeakETH_Gluing`, `MultitapeWeakETH_GridProgram`, `MultitapeWeakETH_HeaderProgram`, `MultitapeWeakETH_IncidenceMemory`, `MultitapeWeakETH_IncidenceProgram`, `MultitapeWeakETH_IncidenceRouting`, `MultitapeWeakETH_InitialHeader`, `MultitapeWeakETH_LaneClamp`, `MultitapeWeakETH_LaneLookup`, `MultitapeWeakETH_LaneValidator`, `MultitapeWeakETH_LeafSyntax`, `MultitapeWeakETH_MotifAdmission`, `MultitapeWeakETH_PackedSwitches`, `MultitapeWeakETH_RankProgram`, `MultitapeWeakETH_RoutedFormula`, `MultitapeWeakETH_SiteCheck`, `MultitapeWeakETH_SiteRows`, `MultitapeWeakETH_SourceProgram`, `MultitapeWeakETH_StackInterpreter`, `MultitapeWeakETH_SwitchBanks`, `MultitapeWeakETH_SwitchChecks`, `MultitapeWeakETH_SwitchColumn`, `MultitapeWeakETH_SwitchFactor`, `MultitapeWeakETH_SwitchOrdinal`, `MultitapeWeakETH_SwitchStage`, `MultitapeWeakETH_SwitchWord`, `MultitapeWeakETH_SyntaxProgram`, `MultitapeWeakETH_TerminalColumns`, `NearSquareRoot_CRTControlledBenes`, `NearSquareRoot_CRTControlledBenesCompiler`, `NearSquareRoot_CRTControlledBenesRaw`, `NearSquareRoot_CRTControlledBenesRead`, `NearSquareRoot_CRTTablePadded`, `NearSquareRoot_InterchangeROMAffineMask`, `VPVNP_CompressedRAMMonomials`, `VPVNP_CompressionBlock`, `VPVNP_CompressionHistory`, `VPVNP_CompressionMonomialHistory`, `VPVNP_CompressionPowers`, `VPVNP_CompressionProcedure`, `VPVNP_CompressionSchedule`, `VPVNP_CompressionState`, `VPVNP_CompressionTemplates`, `VPVNP_CompressorBlockHeaderPlan`, `VPVNP_CompressorBlockHeaderRun`, `VPVNP_CompressorBlockMetadata`, `VPVNP_CompressorBlockProgram`, `VPVNP_CompressorDescriptorHeads`, `VPVNP_CompressorDescriptorScalars`, `VPVNP_CompressorDescriptorSpace`, `VPVNP_CompressorExecutionLevels`, `VPVNP_CompressorFormulaRow`, `VPVNP_CompressorGreedyLevelPlan`, `VPVNP_CompressorGreedyRelocated`, `VPVNP_CompressorLevelCounts`, `VPVNP_CompressorPayloadWrite`, `VPVNP_CompressorRecordChoices`, `VPVNP_CompressorRecordGreedy`, `VPVNP_CompressorRecordGreedyDirectory`, `VPVNP_CompressorRecordGreedyInit`, `VPVNP_CompressorRecordGreedyPrepare`, `VPVNP_CompressorRecordGreedySlots`, `VPVNP_CompressorRecordGreedyWalk`, `VPVNP_CompressorRecordPreimages`, `VPVNP_CompressorRecordRefreshNewSlots`, `VPVNP_CompressorRecordTable`, `VPVNP_CompressorRecordsBlockPlanner`, `VPVNP_CompressorRecordsBundleLists`, `VPVNP_CompressorRecordsCursorWords`, `VPVNP_CompressorRecordsLevelFields`, `VPVNP_CompressorRecordsPhaseRecipe`, `VPVNP_CompressorRecordsRowRecipe`, `VPVNP_CompressorRecordsSchedule`, `VPVNP_CompressorRecordsShrink`, `VPVNP_CompressorRecordsShrinkGreedyLayout`, `VPVNP_CompressorRecordsShrinkRAM`, `VPVNP_CompressorRecordsShrinkRankSpace`, `VPVNP_CompressorRecordsShrinkTagColumn`, `VPVNP_CompressorRecordsShrinkWords`, `VPVNP_CompressorRefreshBlockPlan`, `VPVNP_CompressorRefreshLevelRecipe`, `VPVNP_CompressorRefreshPlacementRows`, `VPVNP_CompressorShrinkLevelSpace`, `VPVNP_CompressorShrinkMotifOrder`, `VPVNP_CompressorShrinkSlotPlan`, `VPVNP_CompressorSlicePreparation`, `VPVNP_CompressorSlotBaseScan`, `VPVNP_CompressorSlotIncidence`, `VPVNP_CompressorSlotLevelRecipe`, `VPVNP_CompressorSlotOutputRecipe`, `VPVNP_CompressorSlotOwnerAux`, `VPVNP_CompressorSlotOwners`, `VPVNP_CompressorSlotScatter`, `VPVNP_CompressorSlotWidthScan`, `VPVNP_CursorPadding`, `VPVNP_DegreeRefresh`, `VPVNP_DegreeRefreshActualStep`, `VPVNP_DegreeRefreshConversion`, `VPVNP_DegreeRefreshCosts`, `VPVNP_DegreeRefreshEntries`, `VPVNP_DegreeRefreshExpansion`, `VPVNP_DegreeRefreshIncidence`, `VPVNP_DegreeRefreshKernel`, `VPVNP_DegreeRefreshMotif`, `VPVNP_DegreeRefreshPass`, `VPVNP_DegreeRefreshPayloads`, `VPVNP_DegreeRefreshPorts`, `VPVNP_DegreeRefreshStep`, `VPVNP_DegreeRefreshWidths`, `VPVNP_ExpanderSlots`, `VPVNP_IteratedCompression`, `VPVNP_LaneReindex`, `VPVNP_LiveAuxiliaryHeaders`, `VPVNP_LiveHeaderBoundedRun`, `VPVNP_LiveNominationSweep`, `VPVNP_LiveNominations`, `VPVNP_LiveStageLinkRun`, `VPVNP_MotifAdmission`, `VPVNP_MotifConversion`, `VPVNP_MotifDemandPadding`, `VPVNP_MotifEntry`, `VPVNP_MotifEntryWitness`, `VPVNP_MotifLocalSelectors`, `VPVNP_MotifPowerExpansion`, `VPVNP_MotifSelector`, `VPVNP_NetworkKernel`, `VPVNP_NetworkMonomialIso`, `VPVNP_NetworkMonomials`, `VPVNP_PackedShrinkStep`, `VPVNP_PackedSubdivision`, `VPVNP_PackingLanes`, `VPVNP_PairSimulationAssembly`, `VPVNP_PairSimulationFinalBits`, `VPVNP_PairSimulationHistory`, `VPVNP_PairSimulationHistoryBounds`, `VPVNP_PairSimulationKernels`, `VPVNP_PairTraversalStageSize`, `VPVNP_PrimedCounterBits`, `VPVNP_PrimedCounterGuessWord`, `VPVNP_PrimedCounterRename`, `VPVNP_PrimedInputRAMChoices`, `VPVNP_PrimedInputRAMFlow`, `VPVNP_PrimedInputRAMFlowComplete`, `VPVNP_PrimedInputRAMFlowEval`, `VPVNP_PrimedInputRAMFlowLinks`, `VPVNP_PrimedInputRAMFlowRun`, `VPVNP_PrimedInputRAMHeaders`, `VPVNP_PrimedInputRAMOnce`, `VPVNP_PrimedStackRAMCode`, `VPVNP_RAMChain`, `VPVNP_RAMChoicePrefix`, `VPVNP_RAMExecution`, `VPVNP_RAMProgram`, `VPVNP_RAMRecordOrder`, `VPVNP_RAMRecords`, `VPVNP_RAMSortCompareCost`, `VPVNP_RAMSuccessor`, `VPVNP_RAMWordBits`, `VPVNP_RefreshHistory`, `VPVNP_RefreshMonomialWitness`, `VPVNP_RefreshProcedure`, `VPVNP_RefreshProcedureRecords`, `VPVNP_RefreshProcedureWitness`, `VPVNP_RegularizedMotifs`, `VPVNP_ShrinkConversion`, `VPVNP_ShrinkEnergy`, `VPVNP_ShrinkFieldBounds`, `VPVNP_ShrinkLayout`, `VPVNP_ShrinkMonomialWitness`, `VPVNP_ShrinkMotif`, `VPVNP_ShrinkPayload`, `VPVNP_ShrinkProcedure`, `VPVNP_ShrinkProcedureWitness`, `VPVNP_ShrinkStateHistory`, `VPVNP_ShrinkStateInput`, `VPVNP_ShrinkStateOutput`, `VPVNP_ShrinkStatePass`, `VPVNP_ShrinkStateWitness`, `VPVNP_ShrinkStep`, `VPVNP_ShrinkingSlots`, `VPVNP_SlotBundleCount`, `VPVNP_SlotBundleNumbering`, `VPVNP_SlotDemandEnergy`, `VPVNP_SlotOtherEnd`, `VPVNP_SlotRegularization`, `VPVNP_SlotSeparation`, `VPVNP_SurvivingSlots`, `VPVNP_WidthRounding`.
--
--   **Imports.** It imports the published bundle `Def_SubexponentialSAT`; the bundles `OAIQ684E000`, `OAIQ684E001` and `OAIQ684E002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E005`, `OAIQ684E006`, `OAIQ684E007` and `OAIQ684E008`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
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
import Mathlib.Data.Int.Star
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
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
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
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Task
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Algorithms on prefix tree encodings

A Task quantifies over a ghost parameter; e.g. at all x in a mathematical specification
domain the program must run taking the tree query(x) to reply(x) with budget ∝ budget(x)+1.
Thus it specifies the procedure directly on encoded inputs; no computable promise
recognition is required. It must work on top of parked data on *all* stacks, and clean
up all auxiliary work. Different algorithms can compose without assumptions about the
number of stacks they privately use. The compile theorem automatically takes care of
finiteness.

A common example (`Easy` below) is when the parameter is the input itself and time is
allowed linear in its encoded size. We use the typeclass `Codec` for most examples;
for example, a pair always costs one more constructor than the concatenation of the
two top-level encodings. We don't need to require that a Codec is injective; we reason
directly about particular encodings and the final theorem will ask for exactly the
output letters. No decoding step is implicit between composing procedures.
-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
variable {X Y Z : Type*}

export Codec (send)

instance instCodecTree : Codec Tree := ⟨id⟩

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Finite
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Bits.instFiniteStateFin _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Constant internal state and finite tables. `parse` is for bounded-depth input and consumes
exactly that value; its continuation, a finite branch tree in the program, can then
operate on any still delimited data.
-/

namespace Code

variable {X Y Z : Type*} [Codec X] [FiniteState X]

instance instFiniteStateSum [Codec Y] [FiniteState Y] : FiniteState (X ⊕ Y) where
  identify a b h := by
    cases a <;> cases b <;> simp_all [FiniteState.identify.eq_iff]

instance instFiniteStateOption : FiniteState (Option X) where
  identify a b h := by
    cases a <;> cases b <;> simp_all [FiniteState.identify.eq_iff]

/-- Arbitrary function of finite codec-decodable input. -/
theorem Easy.finite [Codec Y] (f : X → Y) : Easy f := by
  let nil := Tree.atom false
  have h := Task.finite_select (W := X) id (p := fun _ => nil) (q := fun x => send (f x))
    (a := fun _ => 1) (fun x => ?_)
  have hu := (Task.supply nil (send (X := X))).compose (Task.exchange (fun _ => nil) send)
  refine (hu.compose h).bound 3 fun x => ?_
  · change 0+(1+size x)+1+1≤3*(size x+1)
    omega
  · exact (Task.const (send (f x)) (fun (_ : {y : X // id y=x}) => nil)).conform (fun _ => rfl) (fun _ => rfl) (fun y => congrArg (fun i : X => send (f i)) (show x=y.val from y.property.symm))

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Children
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code.Task
variable {X : Type*}

/-- Call again on each child (de Bruijn index 1 because of map recursion).
Input and output trees for the child need not share a Codec; their encodings
are the query and reply of the task. -/
def listBody : Cmd :=
  splitRoot 0 (give 0)
    (.join (.again 1)
      (.join (move 0 1 2)
        (.join (.again 0)
          (.join (move 1 0 2) (pack 0)))))

def node (start end_ : Cmd) : Cmd :=
  start.join (splitRoot 0 (fun _ => .pass) <|
    (.join (.tie listBody) (.join (pack 0) end_)))

-- exact-ish cost for child ingestion on nodes. Separate D (cost factor) to keep
-- the recursive contribution normalized.
theorem fits_row {a : X → ℕ} {p q : X → Tree}
    {b E} (l : List X) (r : Deck) (D : ℕ)
    (h : ∀ i ∈ l, Fits.value (b::E) b 0 (p i) (q i) (D*a i)) :
    Fits (listBody::b::E) listBody (pile 0 (forest p l) r) (pile 0 (forest q l) r)
      (D*costSum a l+100*(forest q l).count) := by
  induction l generalizing r with
  | nil => exact (fits_bit (b:=false) (c:=give 0) (fits_give false ..)).mono (by simp [Tree.count])
  | cons x l ih =>
    have hx := Fits.again (i:=1) (env := listBody::b::E) (b:=b) (by simp) rfl
      (h x List.mem_cons_self (pile 0 (forest p l) r))
    let G := listBody :: b :: E
    have h₁ := fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide)
      (q x) G (pile 0 (forest p l) r)
    have hl := Fits.again0 (ih (pile 1 (q x) r)
      (fun i e => h i (List.mem_cons_of_mem _ e)))
    rw [pile_comm 1 _ _ 0 _ (by decide)] at h₁
    rw [pile_comm 0 (forest q l) r 1 (q x) (by decide)] at hl
    have h₂ := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide)
      (q x) G (pile 0 (forest q l) r)
    refine (fits_pair (hx.join (h₁.join (hl.join (h₂.join (fits_pack _ _ r 0 G)))))).mono ?_
    simp only [costSum_cons,forest_cons,Tree.count,Nat.mul_add]
    omega

/-- Nonadaptive divide-and-conquer; a side tree may be stored with the children at
each node. `gen` generates child queries and side tree (even at a base case this might
compute and serialize scalar output into the side tree). `recov` uses all child replies
and the untouched side tree. Need budget at each node for these procedures and also
traversing the replies once, and a strictly fuel-decreasing recurrence. -/
theorem children {p q : X → Tree} {a g h : X → ℕ}
    (l : X → List X) (side : X → Tree)
    (gen : Task g p (fun i => .fork (forest p (l i)) (side i)))
    (recov : Task h (fun i => .fork (forest q (l i)) (side i)) q)
    (budget : ∀ x, g x+h x+1+(forest q (l x)).count+costSum a (l x) ≤ a x) :
    Task a p q := by
  obtain ⟨c,C,hc⟩ := gen
  obtain ⟨d,F,hd⟩ := recov
  let D := C+F+120
  let b := node c d
  refine ⟨.tie b,D, fun x E r => ?_⟩
  have he (n) : ∀ i, a i=n → Fits.value (b::E) b 0 (p i) (q i) (D*n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i e r
      subst n
      specialize budget i
      let G := b::E
      have hi (j) (h : j∈l i) : Fits.value G b 0 (p j) (q j) (D*a j) := by
        apply ih (a j) _ j rfl
        have hh : a j ≤ costSum a (l i) := List.single_le_sum (l := List.map a (l i)) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)
        have hu := Tree.count_pos (forest q (l i))
        omega
      have hl := fits_row (l i) (pile 0 (side i) r) D hi
      refine ((hc i G r).join (fits_pair (hl.tie.join ((fits_pack _ _ _ _ _).join (hd i G r))))).mono ?_
      have hz := Nat.mul_le_mul_left D budget
      simp only [D,Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
      omega
  exact ((he _ x rfl r).tie).mono (by simp only [D,Nat.mul_add,Nat.mul_one]; omega)

end Code.Task

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Loop
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code

section Basic
variable {X Y Z : Type*} [Codec X] [Codec Y] [Codec Z]
/-- Fold over a stored list. Intermediate sizes must be bounded---we state a very coarse
version in exponent form, since we will most often apply this lemma in calls with
polynomial bookkeeping. -/
theorem Poly.fold_left {f : X × Y → X} (hp : Poly f)
    (C k : ℕ)
    (h : ∀ (s : List Y × X) (l : List Y), l <+: s.1 →
      size (l.foldl (fun x y => f (x,y)) s.2) ≤ C*(size s+1)^k) :
    Poly (fun i : List Y × X => i.1.foldl (fun x y => f (x,y)) i.2) := by
  let W := List Y × X
  let acc (l : List Y) (x : W) :=
    (x.1.take (x.1.length - l.length)).foldl (fun x y => f (x,y)) x.2
  let w (l) (x : W) := send (acc l x)
  let D (l) (x : W) := l <:+ x.1
  let Q := {i : Y × List Y × W // D (i.1::i.2.1) i.2.2}
  let L (i : Q) := size i.val.2.2
  let input : Q → Y × X := fun i => (i.val.1,acc (i.val.1 :: i.val.2.1) i.val.2.2)
  have hsz : Dom L fun i => size (input i) := by
    apply Dom.mono (((Dom.base L).add (Dom.mul (Dom.const L C) (((Dom.base L).add (Dom.const L 1)).pow k))).add (Dom.const L 1))
    intro i
    have hh := h i.val.2.2 (i.val.2.2.1.take _) (List.take_prefix (i.val.2.2.1.length-(i.val.2.1.length+1)) _)
    change size _ ≤ C*(L i+1)^k at hh
    simp only [input,size_prod,acc,List.length_cons]
    have hz : size i.val.1 ≤ L i := by
      change _ ≤ size (X:=List Y × X) _
      suffices e : size i.val.1 ≤ size i.val.2.2.1 by simp; omega
      have his : i.val.1 ∈ i.val.2.2.1 := i.property.subset List.mem_cons_self
      have his' := List.single_le_sum (l := (i.val.2.2.1).map size) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f:=size) his)
      simp [← costSum_le_length_size]
      change _ ≤ _ + (List.map size i.val.2.2.1).sum + 1
      omega
    omega
  obtain ⟨b,hb,hr⟩ := ((Easy.exchange.poly.compose hp).on hsz)
  obtain ⟨j,M,hm⟩ := hb
  let t (i : W) := M*(size i+1)^j
  have hs := Task.sweep (p:=fun (_ : W) => send) (w:=w) (a:=fun _ _ i => t i) (D:=D)
    (fun v l y ⟨q,hq⟩ => ⟨q++[v],by simpa using hq⟩)
    (show Task _ _ _ from (hr.mono hm).conform (by intro; rfl) (fun i => ?_) (fun i => ?_))
  apply Poly.of_bound (p := fun x => Task.foldCost (fun v _ => t x+size v) x.1)
    ((hs.on (fun i : W => ⟨(i.1,i),List.suffix_rfl⟩)).conform (by intro; rfl) (fun i => by rcases i with ⟨l,u⟩; simp [w,acc] ; rfl
       )
      (fun _ => by simp [w,acc]))
  · -- fold cost = #iterations * t x + size forest
    have eq (x : W) : ∀ (l : List Y), Task.foldCost (fun v l => t x+size v) l =
      t x*l.length + size l := by
      intro l
      induction l <;> simp_all [Task.foldCost,Nat.mul_add]; omega
    refine (((Dom.mul (Dom.const size M) (((Dom.base size).add (Dom.const size 1)).pow j)).mul (Dom.base size)).add (Dom.base size)).mono ?_
    intro i
    have hi : size (X:=W) i = size i.1+size i.2+1 := rfl
    rw [eq]
    have he := costSum_le_length_size i.1
    simp only [t,hi]
    gcongr <;> omega
  · exact send_prod _
  · rcases i with ⟨⟨v,l,i⟩,a⟩
    change send (f (acc (v::l) i,v)) = send (acc l i)
    congr 1
    obtain ⟨r,he⟩ := a
    dsimp at he
    have hh : (r ++ v::l).take (r.length+1)=r++[v] := by rw [List.take_append]; simp
    simp only [acc, ← he,List.length_append,List.length_cons,Nat.add_sub_cancel]
    rw [show r.length+(l.length+1)-l.length = r.length+1 by omega]
    simp [hh,List.foldl_append]

end Basic
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Chunk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Prog
namespace Piecework
variable {X : Type*}
theorem cut_of_length (a : Tally) (x y : List X) (h : a.length=x.length) :
    cutLists (a,x++y)=(x,y) := by simp [cutLists,h]
end Piecework
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Padding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open _root_.OAI.Computability.IntegerMultiplication.Code.Task

@[simp] theorem vacancy (n) : alignment n []=0 := rfl
@[simp] theorem next (n) (u : Unit) (t) : alignment n (u::t)=if alignment n t=0 then n else alignment n t-1 :=
  rfl

theorem recover_tally (s : Tally) : tally s.length = s := by
  induction s with
  | nil => rfl
  | cons _ s ih => simp [ih]

-- maybe calculate if needed
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Strip_Dims
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
namespace Dims

instance instDPin : (s : Tape) → DecidableEq (Pin s)
| [] => inferInstanceAs (DecidableEq Unit)
| i::l =>
  haveI : DecidableEq (Pin l) := instDPin l
  inferInstanceAs (DecidableEq (Fin i × Pin l))
instance instFPin : (s : Tape) → Fintype (Pin s)
| [] => inferInstanceAs (Fintype Unit)
| a::l =>
  haveI : Fintype (Pin l) := instFPin l
  inferInstanceAs (Fintype (Fin a × Pin l))
end Dims
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Strip_Cars
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I : Type}

abbrev together {A : Type*} (f g : A → Tree) := fun a => Tree.fork (f a) (g a)

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Strip_Room
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip.Dims
open Code Code.Task

theorem mergeTally (x y) : tally x ++ tally y = tally (x+y) := by
  induction x with
  | zero => simp [tally]
  | succ x ih =>
    rw [tally_succ,List.cons_append,ih,Nat.add_right_comm,tally_succ]
theorem tallies (n m) : (List.replicate n (tally m)).flatten=tally (n*m) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,ih, mergeTally,Nat.add_mul,Nat.one_mul,Nat.add_comm]

end Strip.Dims

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Strip_Header
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
/-- Regime: designated descriptor channel, from which all polynomial work on ghost
information used on tape must be computable. Scale function and k remain arbitrary. -/
structure Regime (X : Type*) where
  scale : X → ℕ
  header : X → Tree
  gauge : Dom scale (fun i => (header i).count)

namespace Regime
variable {X Y Z : Type*} (r : Regime X)

def Small (a : X → Tree) := Code.Task.BT r.scale r.header a
/-- communicate small types from header -/
def Has [Codec Y] (g : X → Y) := r.Small (send ∘ g)

variable {r}
theorem Small.extent {k : X → Tree} (h : r.Small k) : Dom r.scale (fun i => (k i).count) := Task.BT.length h r.gauge

theorem self : r.Small r.header := (⟨_,Dom.base _,Task.self⟩ : Task.BT _ _ _)

theorem Small.chain {k f : X → Tree} (h : r.Small k) (g : Task.BT r.scale k f) : r.Small f :=
  Task.BT.compose h g

theorem Small.pair {k f : X → Tree} (h : r.Small k) (v : r.Small f) :
    r.Small (together k f) := by
  have c : r.Small (together r.header r.header) := ⟨_,r.gauge,Task.copy _⟩
  obtain ⟨b,d,hd⟩ := h
  obtain ⟨a,i,hi⟩ := v
  apply c.chain (Code.Task.BT.compose (s:=together k f) (u:=together k r.header) _ _)
  · exact ⟨_,d, hd.left _⟩
  · exact ⟨_, (Task.BT.length (⟨_,d,hd⟩ : r.Small k) r.gauge).add i, hi.right _⟩

theorem Small.yes {k : X → Tree} (h : r.Small k) [Codec Y] {v : X → Y}
    (g : ∃ f : Tree→Y, Poly f ∧ ∀ x, f (k x)=v x) :
    r.Has v := by
  obtain ⟨f,a,d⟩ := g
  have z := a.on (q:=k) (p:=r.scale) (by simpa [size,show send (X:=Tree)=id from rfl] using h.extent)
  apply h.chain
  simpa only [Function.comp_def,d,show send (X:=Tree)=id from rfl,id_eq] using z

theorem Has.pair [Codec Y] [Codec Z] {g : X → Y} {f : X → Z} (h : r.Has g) (v : r.Has f) :
    r.Has (fun x => (g x,f x)) := Small.pair h v
theorem Has.thenDo [Codec Y] [Codec Z] {g : X → Y} (h : r.Has g) {f : Y → Z} (a : Poly f) :
    r.Has (fun x => f (g x)) :=
  Small.chain h (a.on (Small.extent h))

theorem Has.ez [Codec Y] [Codec Z] {g : X → Y} (h : r.Has g) {f : Y → Z} (a : Easy f) :
    r.Has (fun x => f (g x)) := Has.thenDo h a.poly
theorem fixed [Codec Y] (v : Y) : r.Has (fun _ => v) :=
  self.yes ⟨fun _ => v, IntegerMultiplication.Code.Poly.const v, fun _ => rfl⟩

end Regime
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Pace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
variable {A S T X Y : Type} [Codec T] [Codec X] [Codec Y]

-- loop over tally, input width grows by fixed additive amount per turn; and stable version.
variable [Codec S]
omit [Codec S] in
theorem ride_t (f : S→S) (l:Tally) (x:S) :
    ride f (l,x)=f^[l.length] x := by
  induction l generalizing x with
  | nil=> rfl
  | cons a t ih=>
    change ride f (t,f x)=_
    simp only [List.length_cons,Function.iterate_succ_apply, ih]

-- additive bound allows iteration
@[fun_prop] theorem Poly.rider (f : S→S) (q:Poly f) (C:ℕ) (d : ∀ i,size (f i)≤ size i+C) :
    Poly (ride f) := by
  apply Poly.fold_left (f:=fun i:S×Unit=> f i.1) (by fun_prop) (C+1) 1
  have z (l:Tally) (x:S) : size (ride f (l,x)) ≤ size x+l.length*C := by
    induction l generalizing x with
    | nil=> simp; rfl
    | cons a l ih=>
      have := ih (f x)
      change size (ride f (l,f x))≤_
      rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      specialize d x; omega
  rintro ⟨l,s⟩ a h
  have hs : a.length ≤ l.length := List.IsPrefix.length_le h
  rw [size_prod,size_tally,Nat.add_mul,pow_one]
  exact (z a s).trans (by nlinarith)
-- more general guards: throughout fold in fixed data, state updated with memory q preserving q. width r bound relative to orig
@[fun_prop] theorem Poly.bounder (f : S × X→X) (q : Poly f) (C:ℕ)
    (d : ∀ (x:S) (y:X),size (f (x,y)) ≤ C * size x + size y) :
    Poly (fun i : Tally × (S×X) => ((f ⟨i.2.1,·⟩)^[i.1.length]) i.2.2) := by
  let F := fun i : (S × X) × Unit => (i.1.1,f i.1)
  have hp : Poly F := by unfold F; fun_prop
  have y (x:S) (j : Tally) (b : X) :
      j.foldl (fun v k=> F (v,k)) (x,b) = (x,(fun b=> f (x,b))^[j.length] b) := by
    induction j generalizing b <;> simp [*,F,List.foldl_cons,Function.iterate_succ_apply] -- ih mentions F
  have d₂ (v : Tally × S × X) (l:Tally) (h : l <+: v.1) :
      size (l.foldl (fun i k=>F (i,k)) v.2) ≤ (2*C+2)*(size v+1)^2 := by
    rcases v with ⟨i,x,b⟩
    simp only [y,size_prod] -- fold
    have e (i : ℕ) (b : X) : size ((fun b=> f (x,b))^[i] b) ≤ size b+(C*size x)*i := by
      induction i generalizing b with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply,Nat.mul_add]; specialize ih (f (x,b)); have := d x b; omega
    have r : l.length ≤ size i := (List.IsPrefix.length_le h).trans (duration i).le
    have t := (e l.length b).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ r) _)
    let u := size i + (size x + size b + 1) + 1
    have k : size x* size i ≤ u^2 := by unfold u; nlinarith
    unfold u at k
    have k₁ := Nat.mul_le_mul_left C k
    nlinarith
  have H := (Poly.fold_left hp _ _ d₂).sndCompose
  have y₁ (x:Tally×S×X) :
      (List.foldl (fun v k=> F (v,k)) x.2 x.1).2=(fun b=> f (x.2.1,b))^[x.1.length] x.2.2 := by
    rcases x with ⟨s,x,y'⟩; exact congrArg Prod.snd (y x s y')
  simpa only [y₁] using H

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Code_Iter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

-- unary comparisons, enumeration, index helpers
namespace Code.Iter
variable {X T Y R : Type} [Codec X] [Codec Y] [Codec T] [Codec R]

@[fun_prop] theorem leader (x:X) : Easy (fun l:List X=>l.headD x) := by
  suffices e : (fun l:List X=>l.headD x) =
    (fun l=> List.casesOn (motive:=fun _=>X) l x (fun u _=>u)) from e ▸ Easy.listCase x Easy.fst
  funext l; cases l <;> rfl
def pick (x : X) (i:List X × Tally) := (i.1.drop i.2.length).headD x
@[fun_prop] theorem facile (x:X) : Easy (pick x) :=
  (Easy.exchange.compose (easy_cut Easy.identity).sndCompose).compose (leader x)
omit [Codec X] in
theorem search (l:List X) (x : X) (n : ℕ) (h:n < l.length) :
    pick x (l,tally n) = l[n] := by
  induction l generalizing n with
  | nil=> contradiction
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact ih n (by simpa using h)
omit [Codec X] in
theorem entry {n : ℕ} (l:Fin n→X) (i:Fin n) (x : X) :
    pick x (List.ofFn l,tally i.val) = l i := by simp [search (List.ofFn l) _ i.val (by simp)]

@[fun_prop] theorem small_easy : Easy (small (X:=X) (Y:=Y)) := by
  have z : Easy (fun p : List X × List Y=> cutLists (ruler p.1,p.2)) := easy_cut (by fun_prop)
  have j : Easy (fun p : List Y=> if p=[] then false else true) := by
    suffices eq : (fun p : List Y=> if p=[] then false else true)=
      (fun l=>List.casesOn (motive:=fun _=>Bool) l false (fun _ _=>true)) from eq ▸ Easy.listCase false (Easy.const _)
    funext l; cases l <;> simp
  have e := z.sndCompose.compose j
  have d (l : List Y) (n:ℕ) : (if l.drop n=[] then false else true)=(decide (n<l.length):Bool) := by
    cases t : l.drop n with
    | nil =>
      have h : l.length≤n := by have := congrArg List.length t; simp at this; omega
      simp [not_lt_of_ge h]
    | cons a b=>
      have h : n<l.length := by have := congrArg List.length t; simp at this; omega
      simp [h]
  unfold small; simpa only [cutLists,ruler_length,d] using e

@[fun_prop] theorem conn_easy : Easy (fun p : Bool × Bool=>p.1 || p.2) :=
  Easy.finite _
@[fun_prop] theorem negate : Easy (fun a:Bool=>!a) := Easy.finite _ -- Bool.not
@[fun_prop] theorem linked : Easy (fun p:List X×List Y=>decide (p.1.length=p.2.length)) := by
  have v : ∀ a b:ℕ,decide (a=b) = (!(decide (a<b) || decide (b<a))) := by
    intro a b
    by_cases s:a=b; subst b; simp
    rcases Nat.lt_or_gt_of_ne s with h|h <;> simp [s,h]
  simp_rw [v]
  change Easy (fun p:List X×List Y=>!(small p || small p.swap))
  apply Easy.compose _ negate
  exact (small_easy.pair (Easy.exchange.compose small_easy)).compose conn_easy

-- extensional enumeration, “unary range”
def lineup (t : Tally) := List.ofFn fun (i:Fin t.length)=> tally (i.val)
@[simp] theorem sizeup (t : Tally) : (lineup t).length=t.length := List.length_ofFn
@[simp] theorem lined (n) :
    lineup (tally n)=List.ofFn fun (i:Fin n)=>tally i.val := by simp [lineup]

def act (x : (List Tally × Tally) × Unit) :=
  (x.1.1++[x.1.2], ()::x.1.2)
theorem done (i:Tally) (a:List Tally) (n:ℕ) :
    i.foldl (fun x k=> act (x,k)) (a,tally n) =
    (a++List.ofFn (fun (j:Fin i.length)=> tally (j.val+n)), tally (i.length+n)) := by
  induction i generalizing a n with
  | nil => simp
  | cons x i ih=>
    change List.foldl _ (a++[tally n], ()::tally n) i=_
    rw [← tally_succ,ih]
    congr 1
    · simp only [List.append_assoc,List.singleton_append,List.length_cons,List.ofFn_succ,Fin.val_zero,Nat.zero_add]
      congr 4; funext; simp [Nat.add_comm,Nat.add_left_comm]
    · -- tally len
      simp [Nat.add_comm,Nat.add_left_comm]

theorem balance (i:Tally) (a:List Tally) (b:Tally) :
    let x := i.foldl (fun x k=>act (x,k)) (a,b)
    (size x.1 ≤ size a+(size b+2*i.length+2)*i.length) ∧
    (size x.2 ≤ size b+2*i.length) := by
  induction i generalizing a b with
  | nil => simp
  | cons w i ih =>
    dsimp only
    specialize ih (a++[b]) (()::b)
    have q : size (()::b)=size b+2 := by simp [show size ()=1 from rfl]; omega
    have z := size_append_right a [b]
    simp only [q,size_cons,size_nil] at * -- simp used?
    change size ((i.foldl _ (a++[b],()::b)).1)≤_ ∧ _
    rw [List.length_cons]
    constructor
    · apply ih.1.trans
      nlinarith
    exact ih.2.trans (by omega)

@[fun_prop] theorem poly_line : Poly lineup := by
  have hp := Poly.fold_left (f:=act) (by unfold act; fun_prop)
    10 2 (by
      rintro ⟨l,v,t⟩ i e
      rw [size_prod,size_prod,size_prod]
      have q := balance i v t
      have z : i.length≤l.length := List.IsPrefix.length_le e
      dsimp only
      have := duration l
      nlinarith [q.1,q.2])
  have v := Poly.compose ((Poly.identity).pair (Poly.const (([]:List Tally),tally 0))) hp.fstCompose
  unfold lineup
  simpa only [done,List.nil_append,Nat.add_zero] using v

end Code.Iter

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Carry_Shrink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Count a unary tape to minimal binary in linear time. Avoid assumed counters at startup. -/
namespace Carry
open Code Bits

theorem parity_d (n:ℕ) : digit (parity n)=n%2 := by
  unfold parity; have z := Nat.mod_lt n (by decide : 0<2)
  by_cases a:n%2=1 <;> simp [a]; omega

def half (t:Tally) : Tally × Bool :=
  machine flop (t,false)

@[fun_prop] theorem halfCost : Easy half := by unfold half; fun_prop
theorem half_v (t:Tally) :
    half t=(tally (t.length/2),parity t.length) := by
  rw [← Code.recover_tally t] -- rewrites everywhere?
  suffices e : ∀ n, half (tally n)=(tally (n/2),parity n) from by rw [e]; simp [tally_length]
  intro n
  induction n using Nat.twoStepInduction with
  | zero=>rfl
  | one=>rfl
  | more n ih _ =>
    rw [tally_succ,tally_succ,half,machine_cons]
    simp only [flop,Bool.cond_false]
    rw [machine_cons]
    simp only [flop, Bool.cond_true]
    unfold half at ih; rw [ih]
    dsimp only
    rw [show (n+2)/2=n/2+1 by omega]
    unfold parity; rw [show (n+2)%2=n%2 by omega]; rfl -- cons appended order

/-- Extensional minimal bits -/
def born (n:ℕ) : Word :=
  if h:n=0 then []
  else parity n::born (n/2)
termination_by n
decreasing_by have := Nat.div_lt_self (by omega : 0<n) (by decide : 1<2); omega
attribute [local simp] half_v
@[simp] theorem born0 : born 0=[] := by rw [born]; rfl
theorem birth {n} (h:0<n) : born n=parity n::born (n/2) := by rw [born,dite_eq_right (by omega)]
theorem birthValue (n) : value (born n)=n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|e
    · simp
    rw [birth e,value_cons,parity_d,ih (n/2) (Nat.div_lt_self e (by decide))]
    omega
theorem birthLen (n) : (born n).length≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih => rcases Nat.eq_zero_or_pos n with rfl|e
              · simp
              rw [birth e,List.length_cons]
              have u := ih (n/2) (Nat.div_lt_self e (by decide))
              omega

theorem condition {X:Type*} [Codec X] {Y} [Codec Y] (p : X→Bool) (f g : X→Y)
    (h:Easy p) (q:Easy f) (r:Easy g) : Easy (fun x=> bif p x then f x else g x) :=
  (h.pair (r.pair q)).compose ((Easy.ifst Easy.fst Easy.snd))

def brood (i : Tally) : List Tally :=
  bif i.isEmpty then [] else [(half i).1]
def initial (p : Tally) := (brood p,(half p).2)
def end_ (x : List Word × Bool) : Word :=
  bif x.1.isEmpty then [] else x.2:: (x.1.headD [])
theorem vacant (X : Type*) [Codec X] : Easy (fun i : List X=> i.isEmpty) := by
  have h (x : List X) : x.isEmpty=List.casesOn (motive:=fun _=>Bool) x true (fun _ _=> false) := by cases x <;> rfl
  simp only [h]; apply Easy.listCase true (f:=fun (_ : X × List X)=>false) (by fun_prop)
  -- by defeq?
@[fun_prop] theorem start_ : Easy initial := by
  unfold initial
  apply Easy.pair _ halfCost.sndCompose
  unfold brood
  exact condition _ _ _ (vacant _) (Easy.const _) (by fun_prop)
@[fun_prop] theorem returns : Easy end_ := by
  unfold end_
  apply condition
  · exact Easy.fst.compose (vacant _)
  · fun_prop
  have v : Easy (fun i:List Word × Bool=>i.1.headD []) := Easy.fst.compose (Iter.leader ([]:Word))
  exact (Easy.snd.pair v).compose Easy.cons

/-- ordinary constructor recovery includes linear scanning costs for the result of a child. -/
@[fun_prop] theorem easy_chart : Easy (fun s:Tally=>born s.length) := by
  let z s := send (X:=Word) (born (s:Tally).length)
  let v (s:Tally) := send (X:=Bool) (half s).2
  have j (s : Tally) : (Task.forest z (brood s)).count ≤ size s+4 := by
    let n := s.length
    cases h:s.isEmpty with
    | false=>
      simp only [brood,h,Bool.cond_false,Task.forest_cons,Task.forest_nil,Tree.count]
      change size (born (half s).1.length)+1+1 ≤ _
      rw [size_word,half_v,size_tally]
      dsimp only; rw [tally_length]
      have t := birthLen (s.length/2); omega
    | true=> simp [brood,h,Tree.count]
  let q (s:Tally) := size s+4
  have g := Task.children (p:=send) (q:=z) (a:=fun s=> 32*(size s)) (g:=size)
    (h:=fun s=> q s+2) brood v
    (start_.conform (fun _=>rfl) (fun _=>rfl) (fun x=> by simp only [initial,send_prod,v,Task.forest_send]))
    (show Task _ _ _ from ?_)
    (fun s=> by
      unfold q
      specialize j s
      cases h:s.isEmpty with
      | true=>
        rw [show brood s=[] by simp [brood,h],costSum_nil]
        simp only [Task.forest_nil,Tree.count]
        have v := size_pos s; omega
      | false=>
        have v : 0 < s.length := by
          cases s <;> simp at *
        simp only [brood,h,Bool.cond_false,costSum_cons,costSum_nil,half_v] at j ⊢
        simp_rw [size_tally, tally_length] at *
        omega)
  · exact g.bound 33 (by intro x; omega) -- bound C*(size+1)
  -- map to end_, matches
  let Q (x:Tally) := ((brood x).map fun s=> born s.length,(half x).2)
  have e := (returns).on Q
  have t (x:Tally) : Task.forest z (brood x) = send (Q x).1 := by
    unfold Q z; dsimp only; rw [← Task.forest_send, Task.forest_map]
  refine (e.conform (fun x=>rfl) (fun x=> by rw [t]; exact Code.send_prod ..) ?_).mono ?_
  · intro s
    cases s with
    | nil=> simp [Q,z,brood,end_,List.isEmpty]
    | cons b s=> simp [Q,z,brood,end_,List.isEmpty,birth (Nat.zero_lt_succ _)]
  intro x
  rw [size_prod,show size (Q x).2=1 from rfl]
  have u := j x
  rw [t] at u; change size (Q x).1≤ _ at u
  unfold q; omega
end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Carry_Small
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Poly trim and logarithm. -/
namespace Carry
open Code Bits
-- reading little endian, trim
def tack (p : Word×Bool) : Word :=
  bif p.1.isEmpty && !p.2 then [] else p.2::p.1
def cut (t:Word) := t.reverse.foldl (fun x b=> tack (x,b)) []
@[fun_prop] theorem polyCut : Poly cut := by
  have a : Easy tack := by
    have i : Easy (fun p:Word×Bool=> p.1.isEmpty && !p.2) := by
      apply Easy.compose (f:=fun p:Word×Bool => (p.1.isEmpty,p.2)) (g:=fun p:Bool × Bool=>p.1 && !p.2)
      · exact (Easy.fst.compose (vacant _)).pair Easy.snd
      exact Easy.finite _
    unfold tack
    exact condition _ _ _ i (Easy.const _) (by fun_prop)
  have t := Poly.fold_left a.poly 4 1 (fun i l e=> ?_)
  exact (Easy.poly (f:=fun x:Word=> (x.reverse,([]:Word))) (by fun_prop)).compose t
  have v (x:Word) (y:Word) : size (y.foldl (fun x b=>tack (x,b)) x) ≤ size x+2*y.length := by
    induction y generalizing x with
    | nil=>simp
    | cons b l ih=>
      apply (ih (tack (x,b))).trans
      unfold tack; cases h:x.isEmpty && !b <;> simp [show size b=1 from rfl] <;> omega
  have h := v i.2 l
  have p := List.IsPrefix.length_le e
  rw [pow_one,size_prod]; have := Code.duration i.1; omega

@[simp] theorem cut_nil : cut []=[] := rfl
@[simp] theorem cuts (b l) : cut (b::l)=tack (cut l,b) := by simp [cut,List.foldl_append]

theorem cut_v (x:Word) :
    value (cut x)=value x ∧ (cut x).length≤x.length ∧
    (cut x = [] ∨ ∃ s,cut x=s++[true]) := by
  induction x with
  | nil=> exact ⟨rfl,le_rfl, Or.inl rfl⟩
  | cons b x ih=>
    obtain ⟨a,l,h|⟨s,h⟩⟩ := ih
    · cases b <;> simp [tack,h,h ▸ a.symm]
    have v : (s++[true]).isEmpty=false := by cases s <;> rfl
    simp only [← a, value_cons,cuts,tack,h,v,
      Bool.false_and, Bool.cond_false,List.length_cons]
    refine ⟨?_,by rw [h] at l; omega,Or.inr ⟨b::s,rfl⟩⟩
    trivial

theorem crown (s) : 2^s.length ≤ value (s++[true]) := by
  rw [value_append]; simp

def dec_ (x:Word) : Word :=
  let i:= Bits.sub (x,[true])
  bif i.2 then [] else i.1
theorem dec_v (x) :
    value (dec_ x)=value x-1 := by
  unfold dec_
  dsimp only
  cases h:(Bits.sub (x,[true])).2
  · rw [Bool.cond_false,Bits.sub_val_le]
    · simp
    have u := Bits.sub_borrow x [true]
    rw [h] at u
    have t := u.not.mp Bool.noConfusion; exact le_of_not_gt t
  · simp only [Bool.cond_true,value_nil]
    have u := (Bits.sub_borrow x [true]).mp h
    simp at u
    omega

@[fun_prop] theorem easy_dec : Easy dec_ :=
  (show Easy (fun x:Word=>Bits.sub (x,[true])) from by fun_prop).compose
    (condition _ _ _ Easy.snd (Easy.const _) Easy.fst)

theorem measure (n) (x: Word) (h:value x=n-1) (a: x=[] ∨∃ s,x=s++[true]) :
    Nat.clog 2 n=x.length := by
  obtain h₀|⟨s,rfl⟩ := a
  · subst x
    simp only [List.length_nil]
    apply Nat.eq_zero_of_le_zero
    rw [Nat.clog_le_iff_le_pow (by decide)]
    change 0 = n-1 at h; omega
  apply Nat.le_antisymm
  · apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    have p := value_lt (s++[true])
    omega
  · have p := crown s
    have e : s.length < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by
      have t: 0< (2:ℕ)^s.length := by positivity
      omega)
    simpa using e

def light (x:Word) : Tally := ruler (cut (dec_ x))

@[fun_prop] theorem lightPoly : Poly light :=
  (easy_dec.poly.compose polyCut).compose (Easy.ruler Easy.identity).poly

theorem light_v (x) : light x = tally (Nat.clog 2 (value x)) := by
  rw [measure _ (cut (dec_ x)) ((cut_v _).1.trans (dec_v x)) (cut_v _).2.2]
  unfold light; simp [ruler,tally]
end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Carry_Accum
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Carry
open Bits Code
/- Poly fold with common data. Allows additive C*(size control + size each input), startup arbitrary
rather than restricting fold seed, convenient. -/
variable {A X Y:Type} [Codec A] [Codec X] [Codec Y]

@[fun_prop] theorem polyTrek (f : A × X × Y → X) (h:Poly f) (C:ℕ)
    (e:∀ (p:A) (x:X) (y:Y), size (f (p,x,y)) ≤ size x + C*(size p+size y)) :
    Poly (trek f) := by
  let F (i:(A × X)×Y) := (i.1.1,f (i.1.1,i.1.2,i.2))
  have H : Poly F := by unfold F; fun_prop
  have r (i:List Y) (p:A) (x:X) :
      i.foldl (fun v b=>F (v,b)) (p,x) = (p, trek f (i,p,x)) := by
    induction i generalizing x with
    | nil=>rfl
    | cons a i ih=>
      change List.foldl _ (p,f (p,x,a)) i=_
      rw [ih]; rfl
  have launch := (Poly.fold_left H (4*(C+1)) 2 (by
    rintro ⟨l,v,x⟩ a t
    dsimp only
    have w (a : List Y) (x): size (trek f (a,v,x)) ≤ size x+C*size v*a.length+C*costSum size a := by
      induction a generalizing x with
      | nil=>simp; rfl
      | cons i a ih=>
        change size (trek f (a,v,f (v,x,i))) ≤ _
        rw [List.length_cons,costSum_cons,Nat.mul_add,Nat.mul_add]
        specialize ih (f (v,x,i))
        have s := e v x i
        rw [Nat.mul_add] at s; omega
    rw [r,size_prod,size_prod,size_prod]
    obtain ⟨d,v'⟩ := t
    have W := costSum_le_length_size l
    change a++d=l at v'
    rw [← v',costSum_cat,List.length_append] at W
    rw [v'] at W
    have i := w a x
    let u:= size v+ size x+size l+5
    have q := Nat.mul_le_mul_left (C*size v) (show a.length ≤ size l by omega)
    have t := Nat.mul_le_mul_left C (show costSum size a ≤ size l by omega)
    have B := Nat.mul_le_mul_left C (show size v*size l≤ (size l+(size v+size x+1)+1+1)^2 by nlinarith)
    nlinarith [Nat.mul_le_mul_left C (show size l ≤ (size l+(size v+size x+1)+1+1)^2 by nlinarith)])).sndCompose
  have v (i:List Y×A×X): (List.foldl (fun v b=>F (v,b)) i.2 i.1).2= trek f i := by
    rcases i with ⟨l,a,x⟩; exact congrArg Prod.snd (r l a x)
  simpa only [v] using launch

-- arithmetic mixins
abbrev Two := Word × Word
@[fun_prop] theorem swift : Poly (fun i:Two=>Bits.add i) := (Bits.easy_add Easy.identity).poly
@[fun_prop] theorem minus : Poly (fun i:Two=>Bits.sub i) := (Bits.easy_sub Easy.identity).poly

def lt_ (p:Two) : Bool := (Bits.sub p).2
@[fun_prop] theorem ltPoly : Poly lt_ := minus.sndCompose
theorem lt_r (x y : Word) : lt_ (x,y)=decide (value x<value y) := by
  cases h:lt_ (x,y)
  · suffices t : ¬value x<value y by simp [t]
    intro a; have z : lt_ (x,y)=true := (sub_borrow x y).2 a; simp_all
  · simp [(sub_borrow x y).mp h]
def sub0 (p:Two) : Word :=
  bif lt_ p then [] else (Bits.sub p).1
@[fun_prop] theorem sub0_r : Poly sub0 := by unfold sub0; fun_prop
@[simp] theorem sub0_v (x y: Word) : value (sub0 (x,y))=value x-value y := by
  unfold sub0
  by_cases v:value x<value y
  · rw [lt_r,decide_eq_true v,Bool.cond_true,value_nil]; omega
  rw [lt_r,decide_eq_false v,Bool.cond_false,sub_val_le _ _ (le_of_not_gt v)]

-- schoolbook shift-add, to avoid dependency on Toom estimates
def Xstep (p : Word×Word×Bool) :=
  Bits.add (false::p.2.1, bif p.2.2 then p.1 else [])
@[fun_prop] theorem xCost : Poly Xstep := by unfold Xstep; fun_prop
theorem xLen (s x:Word) (b:Bool) :
    (Xstep (s,x,b)).length ≤ x.length+s.length+2 := by
  unfold Xstep; cases b <;> simp [add_length]; omega

theorem xSize (s x:Word) (b:Bool) :
    size (Xstep (s,x,b)) ≤ size x+3*(size s+size b) := by
  simp only [size_word,show size b=1 from rfl]
  have := xLen s x b; omega
def school (i:Two) := trek Xstep (i.2.reverse,i.1,([]:Word))

@[fun_prop] theorem polySchool : Poly school := by
  unfold school
  exact (show Easy (fun i:Two=> (i.2.reverse,i.1,([]:Word))) from by fun_prop).poly.compose
    (polyTrek _ xCost 3 xSize)

@[simp] theorem school0 (x: Word) : school (x,[])=[] := rfl
theorem school_c (x y:Word) (b:Bool) :
    school (x,b::y)=Xstep (x,school (x,y),b) := by simp [school,trek,List.foldl_append]
@[simp] theorem school_exact (x y:Word) :
    value (school (x,y))=value x*value y := by
  induction y with
  | nil=>simp
  | cons b y ih => rw [school_c]; unfold Xstep; cases b <;> simp [add_val,ih] <;> ring

-- for true needed length always resize to sum.
def times0 (x:Two) := Bits.resize (ruler (x.1++x.2),school x)
@[fun_prop] theorem polyTime : Poly times0 :=
  (((show Easy (fun x:Two=>ruler (x.1++x.2)) from by fun_prop).poly).pair polySchool).compose (easy_resize Easy.identity).poly
theorem sizeTime (x y:Word) :
    times0 (x,y)=Bits.sized (x.length+y.length) (school (x,y)) := by
  unfold times0 sized; simp [ruler,tally]
theorem tm_length (x y:Word) :
    List.length (times0 (x,y))=x.length+y.length := by rw [sizeTime,sized_length]
theorem tm_value (x y:Word) :
    value (times0 (x,y))=value x*value y := by
  rw [sizeTime,sized_low,school_exact,pow_add]
  apply Nat.mod_eq_of_lt
  exact Nat.mul_lt_mul_of_lt_of_lt (value_lt _) (value_lt _)
end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Carry_Remainder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Carry
open Code Bits
-- if divide by zero, branch explicitly
abbrev Wstep := Word × Two × Bool
abbrev twice_ (p:Wstep) := p.2.2::p.2.1.2
abbrev borrow_ (p:Wstep) := Bits.sub (twice_ p,p.1)
def quest (p: Wstep) : Two :=
  let z := borrow_ p
  bif z.2 then (false::p.2.1.1,twice_ p) else (true::p.2.1.1,z.1)
@[fun_prop] theorem polyQuest : Poly quest := by
  unfold quest borrow_ twice_
  fun_prop

theorem sizeQuest (u:Word) (t:Two) (b:Bool) :
    size (quest (u,t,b)) ≤ size t+8*(size u+size b) := by
  unfold quest borrow_ twice_
  dsimp only
  cases h:(Bits.sub (b::t.2,u)).2
  all_goals simp only [Bool.cond_true,Bool.cond_false,size_prod,sub_length,size_word,List.length_cons,
    show size b=1 from rfl]; omega
def divide (p:Two) : Two := trek quest (p.1.reverse,p.2,([]:Word),([]:Word))
@[fun_prop] theorem polyDivide : Poly divide := by
  unfold divide
  exact Poly.compose (show Poly (fun p:Two=> (p.1.reverse,p.2,([]:Word),([]:Word))) from by fun_prop) (polyTrek _ polyQuest 8 sizeQuest)
theorem divide_nil (p:Word): divide ([],p)=([],[]) := rfl
theorem divide_cons b (x y:Word):
    divide (b::x,y)=quest (y,divide (x,y),b) := by simp [trek,divide,List.foldl_append]

theorem divides (x y:Word) (h:0<value y):
    let s := divide (x,y)
    value s.1 * value y+ value s.2=value x ∧ value s.2 < value y := by
  induction x with
  | nil=> simp [divide_nil,h]
  | cons b x ih =>
    rw [divide_cons]
    let s:= divide (x,y)
    let t:=b::s.2
    let g:=Bits.sub (t,y)
    change _*value y+_= _ ∧ _ < value y
    unfold quest borrow_
    dsimp only
    have e : value t=digit b+2*value s.2 := rfl
    change value s.1*value y+value s.2=value x ∧ value s.2 < value y at ih
    cases h':g.2 with
    | true=>
      change value ((bif true then (false::s.1,t) else (true::s.1,g.1)).1)*_+
        value ((bif true then (false::s.1,t) else (true::s.1,g.1)).2)=_ ∧ value ((bif true then (false::s.1,t) else (true::s.1,g.1)).2)<_
      have h₁:= (sub_borrow t y).mp h'

      simp only [Bool.cond_true,value_cons,d0,e]
      rw [zero_add,Nat.mul_assoc]
      omega
    | false=>
      change value ((bif false then (false::s.1,t) else (true::s.1,g.1)).1)*_+
        value ((bif false then (false::s.1,t) else (true::s.1,g.1)).2)=_ ∧ value ((bif false then (false::s.1,t) else (true::s.1,g.1)).2)<_
      have h₁ : value y ≤ value t := by
        apply le_of_not_gt; intro u; have z : g.2=true := (sub_borrow t y).mpr u
        simp_all
      have q : value g.1+value y = value t := by unfold g; rw [sub_val_le _ _ h₁,Nat.sub_add_cancel h₁]

      simp only [Bool.cond_false,value_cons,d1,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
      have v := digit_le b
      omega

def nat_div (p:Two):Two :=
  bif lt_ ([],p.2) then divide p else (([]:Word),p.1)
@[fun_prop] theorem polyND : Poly nat_div := by unfold nat_div; fun_prop

theorem division_rules (x y:Word) :
    let s:=nat_div (x,y)
    value s.1=value x / value y ∧ value s.2=value x % value y := by
  by_cases h:0<value y
  · have i : lt_ ([],y)=true := by rw [lt_r, decide_eq_true_eq]; exact h
    rw [nat_div,i]; dsimp only
    simp only [Bool.cond_true]
    obtain ⟨t,a⟩ := divides x y h
    let s:=divide (x,y)
    -- use Nat add-mul lemmas
    rw [← t,Nat.add_comm _ (value _),Nat.mul_comm _ (value y),Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt a,Nat.mod_eq_of_lt a,Nat.zero_add]
    exact ⟨rfl,rfl⟩
  have z:value y=0:=by omega
  unfold nat_div; simp [lt_r,z]
end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Carry_Square
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Carry
open Code Bits

def flash (i:Tally):Word:= fill false i ++ [true]
@[simp] theorem flash_v (i:Tally) : value (flash i)=2^i.length := by simp [flash,fill,value_append]
@[fun_prop] theorem easy_flash : Easy flash := by unfold flash; fun_prop

def rain (n:Tally):List Word:=
  ((Iter.lineup n).map flash).reverse
@[fun_prop] theorem rainPoly : Poly rain := by
  unfold rain
  exact (Iter.poly_line.compose (easy_flash.mapping.poly)).rev

theorem rain_rule (i:ℕ):
    rain (tally (i+1))=flash (tally i)::rain (tally i) := by
  unfold rain
  simp only [Iter.lined,List.ofFn_succ',Fin.val_last,Fin.val_castSucc,List.concat_eq_append,List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

def guess (i: Word×Word×Word) := Bits.add i.2

def exam (i:Word × Word × Word) : Word :=
  bif lt_ (i.1,times0 (guess i,guess i)) then i.2.1 else guess i
@[fun_prop] theorem checks : Poly exam := by
  unfold exam guess; fun_prop

theorem exam_len (a x q:Word) :
    (exam (a,x,q)).length ≤ x.length+q.length+1 := by
  unfold exam; cases h:lt_ _ <;> simp [guess]; omega
theorem exam_size (a x q:Word) :
    size (exam (a,x,q)) ≤ size x+4*(size a+size q) := by
  simp only [size_word]; have := exam_len a x q; omega

def rescue (x:Word):Word := trek exam (rain (ruler x),x,[])

@[fun_prop] theorem rescuePoly : Poly rescue := by
  have p:= (Easy.ruler (X:=Bool) Easy.identity).poly.compose rainPoly
  exact (show Poly (fun x:Word=> (rain (ruler x),x,([]:Word))) from by fun_prop (maxTransitionDepth:=3)).compose (polyTrek _ checks 4 exam_size)

theorem single (a x:Word) (p:ℕ) (n _n' m:ℕ)
    (e : value a=n) (v : value x=m)
    (h : m≤n.sqrt) (q : n.sqrt < m+2^(p+1)) :
    let y:= value (exam (a,x,flash (tally p)))
    y≤n.sqrt ∧ n.sqrt<y+2^p := by
  unfold exam guess
  dsimp only
  rw [lt_r,tm_value, add_val,e,v,flash_v,tally_length]
  by_cases k : n < (m+2^p)*(m+2^p)
  · rw [decide_eq_true k,Bool.cond_true,v]
    exact ⟨h,Nat.sqrt_lt.mpr k⟩
  rw [decide_eq_false k,Bool.cond_false, Bits.add_val,flash_v,tally_length,v]
  rw [pow_succ] at q
  exact ⟨Nat.le_sqrt.mpr (le_of_not_gt k),by omega⟩

theorem allSteps (p:ℕ) (a x:Word)
    (h : value x ≤ (value a).sqrt) (q : (value a).sqrt < value x+2^p) :
    value (trek exam (rain (tally p),a,x))=(value a).sqrt := by
  induction p generalizing x with
  | zero=>
    change value x = _
    rw [pow_zero] at q; omega
  | succ p ih=>
    rw [rain_rule]
    change value (trek exam (rain (tally p),a,exam (a,x,flash (tally p))))=_
    have u:= single a x p _ 0 _ rfl rfl h q
    exact ih _ u.1 u.2
theorem rescued (x) :
    value (rescue x)=(value x).sqrt := by
  unfold rescue
  rw [show ruler x=tally x.length by simp [tally,ruler]]
  apply allSteps x.length x []
  · simp
  rw [value_nil,Nat.zero_add]
  exact (Nat.sqrt_le_self _).trans_lt (value_lt _)
end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Carry_Many
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Carry
open Code Bits

def count (x:Word) (t: List Word) : Word :=
  trek (fun i:Unit × Word × Word=> times0 i.2) (t,(),x)
theorem countPoly : Poly (fun i : Word × List Word=> count i.1 i.2) := by
  exact Poly.compose (show Poly (fun i : Word × List Word=> (i.2,(),i.1)) from by fun_prop)
    (polyTrek _ (by fun_prop) 1 (by
      intro _ x y
      simp only [size_word,tm_length,one_mul]; omega))

theorem countVal (x:Word) (l:List Word) :
    value (count x l) = value x * (l.map Bits.value).prod := by
  induction l generalizing x with
  | nil=> simp; rfl
  | cons a l ih =>
    change value (count (times0 (x,a)) l) = _
    rw [ih,tm_value,List.map_cons,List.prod_cons,Nat.mul_assoc]

def fires (p:Word × Tally) : Word :=
  count [true] (p.2.map fun _=>p.1)

@[fun_prop] theorem firesPoly : Poly fires := by
  have v : Poly (fun p:Word × Tally=>p.2.map fun _=>p.1) :=
    Easy.exchange.poly.compose Packed.chamber
  exact ((Code.Poly.const ([true]:Word)).pair v).compose countPoly

theorem fires_r (x:Word) (u:Tally) :
    value (fires (x,u))=value x^u.length := by simp [fires,countVal,List.map_const']

end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Carry_Wide
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- convert arbitrary binary to unary in polynomial length+numeric value. -/
namespace Carry
open Code Bits

def swell (i : Bool × Tally) :=
  let s := i.2++i.2
  bif i.1 then ()::s else s
@[fun_prop] theorem easy_swell : Easy swell := by
  unfold swell
  dsimp only
  apply condition <;> fun_prop

theorem swell_v (b:Bool) (n:ℕ):swell (b,tally n)=tally (digit b + 2*n) := by
  have e : tally n++tally n=tally (2*n) := by simp only [IntegerMultiplication.Strip.Dims.mergeTally, two_mul]
  unfold swell
  cases b <;> simp only [Bool.cond_true,Bool.cond_false,d1,d0,e,Nat.zero_add]
  rw [show 1+2*n=(2*n)+1 by omega]; rfl

/-- canonical Unary extraction. Any amount paid (also true linear in needed
number of nodes). -/
theorem rice : Computes (fun t=> size t + value t) (fun t=>tally (value t)) := by
  let f (t:Word):Unit→Tree := fun _=>send (tally (value t))
  let I := {s:Bool × Word × Unit // True}
  have h := Task.foldRight (p:=fun (_:Unit) (b:Bool)=> send b) (f:=f)
    (seed:=fun _=>send ([]:Tally))
    (b:=fun _=>0)
    (a:=fun (i:Bool) (s:Word) (_:Unit)=>2*value s+3) (D:=fun _ _=>True)
    (fun _ _ _ _=>trivial)
    (show Task _ _ _ from Task.self)
    (show Task _ _ _ from ?_)
  swap
  · let X (i:I) := (i.val.1,tally (value i.val.2.1))
    refine (easy_swell.on X).conform (fun i=>?_) (fun i=>send_prod ..) (fun i=> ?_)
    · unfold X; rw [size_prod,size_tally,tally_length,show size (i.val.1:Bool)=1 from rfl]
      omega
    rw [show swell (X i)= _ from swell_v ..]; rfl
  let g (b : Bool) (s:Word):=2*value s+3+(send b).count
  let z (b:Bool) (s:Word) := g b s +1
  -- sum over suffix values telescopes
  have b (s:Word) :
      Task.foldCost g s ≤ 10*s.length+2*value s+1 := by
    induction s with
    | nil=>simp [Task.foldCost]
    | cons x s ih =>
      rw [value_cons,List.length_cons,Task.foldCost, show g x s=2*value s+4 from rfl]
      omega
  have hp := h.on (fun t:Word=>⟨(t,()),trivial⟩)
  let nil:=send ([]:Tally)
  have u := (Task.supply nil (send (X:=Word))).compose (Task.exchange (fun _=>nil) send)
  have p : Task (fun s:Word=>Task.foldCost g s) (fun t=>Tree.fork (send t) nil)
      (fun s=>send (tally (value s))) := by
    simpa only [Task.forest_send,zero_add] using hp
  refine (u.compose p).bound 12 (fun x=> ?_)
  change 0+(nil.count+size x)+Task.foldCost g x+1≤_
  have e := b x; simp only [size_word,show nil.count=1 from rfl]; omega
end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Staff_Nat
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Staff
open Strip Code Dims Iter
-- cash functions (use Tally abbrev!)
abbrev Buck := Code.Tally
abbrev box (k : ℕ) := tally k

variable {I : Type} (r : Regime I)
def Realizes (a : I → ℕ) :=
  r.Has (box ∘ a)
def Classified (f : I→Prop) := ∃ s:I→ Bool, r.Has s ∧ ∀ i,f i ↔ s i=true
variable {r}

namespace Realizes
variable {u v : I→ℕ} (x : Realizes r u) (y : Realizes r v)
include x y
theorem plus :
    Realizes r (fun i=>u i+v i) := by
  simpa only [Realizes,Function.comp_def,Dims.mergeTally,box] using
    (Strip.Regime.Has.pair x y).ez Easy.append
theorem times :
    Realizes r (fun i=> u i*v i) := by
  have z := ((Strip.Regime.Has.pair x y).thenDo (Packed.chamber (X:=Tally))).ez Easy.flatten
  simp only [Function.comp_def,Realizes,box,List.map_const',tally_length,Dims.tallies] at z ⊢ -- map tally
  exact z
theorem minused :
    Realizes r (fun i=> u i-v i) := by
  have z := (Regime.Has.pair y x).ez (easy_cut easy_id).sndCompose
  simpa only [Function.comp_def,Realizes,box,cutLists,tally_length,tally,List.drop_replicate,List.length_replicate] using z
omit x y in
theorem fix (k:ℕ) :
    Realizes r (fun _=> k) := Regime.fixed _
end Realizes
-- Unary division. algorithm for mod 0 choose dividend.
abbrev divData := Buck × Buck -- accum Q and rem, forward in count.
def inject (x : Buck × divData) : divData :=
  let next := ()::x.2.2
  bif decide (next.length=x.1.length) then (()::x.2.1,[]) else (x.2.1,next)
@[fun_prop] theorem stable : Poly inject := by
  have e : Poly (fun x:Buck× Buck=> decide (x.1.length=x.2.length)) := linked.poly
  have z : Poly (fun x:Buck× divData=> decide ((()::x.2.2).length=x.1.length)) :=
    (Poly.compose (show Poly (fun x:Buck× divData=> (()::x.2.2,x.1)) from by fun_prop) e)
  unfold inject; dsimp only
  fun_prop

def quot (x : Buck × Buck) :=
  ((fun p => inject (x.2,p))^[x.1.length]) ([],[])
@[fun_prop] theorem stable_q : Poly quot := by
  have e := Poly.bounder inject stable 4 (by
    intro x y
    rcases y with ⟨p,q⟩
    unfold inject
    dsimp only
    rw [size_prod,size_tally,size_tally,size_tally]
    cases v : decide (((()::q).length)=x.length) -- ?
    all_goals simp only [Bool.cond_false,Bool.cond_true,List.length_cons,List.length_nil,size_prod,size_tally]; omega)
  exact (show Poly (fun x:Buck × Buck=> (x.1,x.2,([]:Buck),([]:Buck))) from by fun_prop).compose e

theorem money (h:ℕ) (q : Buck) :
    ((fun p:divData=> inject (q,p))^[h]) ([],[])=(box (h/q.length),box (h%q.length)) := by
  by_cases y : q.length=0
  · induction h with
    | zero => simp [box,tally]
    | succ h ih =>
      rw [Function.iterate_succ_apply',ih]; simp [inject,y,box]
  induction h with
  | zero=> simp [box,tally]
  | succ h ih =>
    rw [Function.iterate_succ_apply', ih]
    have q₁ := Nat.mod_lt h (Nat.pos_of_ne_zero y)
    have q₂ := (Nat.div_add_mod h q.length) -- uses divisor first?
    have u : h=q.length*(h/q.length)+h%q.length := by simpa using (Nat.div_add_mod h q.length).symm
    unfold inject
    simp only [List.length_cons,box,tally_length]
    by_cases e : h%q.length+1=q.length <;> simp only [e,decide_true,decide_false,Bool.cond_true,Bool.cond_false]
    · have eq : h%q.length+1=q.length := by simpa using e
      have eq' : h+1=q.length*(h/q.length+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      conv_rhs => rw [eq']
      simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero y)]
      rfl
    · have eq : h%q.length+1<q.length := by omega
      have eq' : h+1=q.length*(h/q.length)+(h%q.length+1) := by omega
      conv_rhs => rw [eq',Nat.add_comm (q.length*_),Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero y),Nat.div_eq_of_lt eq, Nat.mod_eq_of_lt eq]
      simp

@[simp] theorem quot_r (n k : ℕ) : quot (box n,box k)=(box (n/k),box (n%k)) := by
  unfold quot; simp [money,box]

namespace Realizes
variable {r : Regime I} {x y : I→ℕ} (v : Realizes r x) (w : Realizes r y)
include v w
theorem dividing :
    Realizes r (fun i=> x i/y i) := by
  simpa only [Realizes,Function.comp_def,quot_r] using
    (Regime.Has.pair v w).thenDo stable_q.fstCompose
end Realizes
-- transfer Realizes premise across any Has tally from back transport
end Staff

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Staff_Tabs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Staff
open Code Strip Iter
variable {I : Type} (n : I→ℕ) {r : Regime I}

theorem diameter (m : I→ℕ) (q : Realizes r m) :
    Dom r.scale m := (Regime.Small.extent (r:=r) (k:=fun i=>send (tally (m i))) q).mono (fun i=> by
  change _ ≤ size (tally _); rw [size_tally,tally_length]; omega)

end Staff

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Carry_Figure
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Carry
open Code Bits Staff Strip

/- Closed header/setup language for polynomial time binary magnitudes with polynomial bit
length; can mint unary output on demand when the analysis validates its allowance. No random access.
-/
variable {I : Type} (r : Regime I)
def Figure (a : I→ℕ) : Prop := ∃ x:I→Word,r.Has x ∧ ∀ i,Bits.value (x i)=a i
namespace Figure
variable {r}
variable {a b : I→ℕ} (u:Figure r a) (v: Figure r b)
include u
theorem lift1 {f : Word→Word} (p:Poly f) {g:ℕ→ℕ} (t : ∀ x,value (f x)=g (value x)) :
    Figure r (fun i=>g (a i)) := by
  obtain ⟨x,h,e⟩ := u
  exact ⟨f ∘ x,h.thenDo p,by intro i; rw [Function.comp_apply,t,e]⟩
include v
theorem lift2 {f : Two→Word} (p:Poly f) {g:ℕ→ℕ→ℕ}
    (t : ∀ x y,value (f (x,y))=g (value x) (value y)) :
    Figure r (fun i=>g (a i) (b i)) := by
  obtain ⟨x,h,e⟩ := u
  obtain ⟨y,m,z⟩ := v
  exact ⟨fun i=> f (x i,y i),(h.pair m).thenDo p,fun i=> by rw [t,e,z]⟩
omit u v
theorem natural (n:ℕ) :
    Figure r (fun _=>n) := ⟨fun _=>born n,Regime.fixed _,fun _i=>birthValue n⟩
theorem of_spoken (p : Realizes r a) :
    Figure r a := by
  have q := Regime.Has.ez (g:=fun i=>tally (a i)) p easy_chart
  simp only [tally_length] at q
  exact ⟨born ∘ a,q,fun i=>birthValue _⟩
include u v
theorem added : Figure r (fun i=>a i+b i) :=
  lift2 u v swift add_val
theorem subtracted : Figure r (fun i=>a i-b i) :=
  lift2 u v sub0_r sub0_v
theorem multiplied : Figure r (fun i=>a i*b i) :=
  lift2 u v polyTime tm_value
theorem quotients : Figure r (fun i=> a i/b i) :=
  lift2 u v polyND.fstCompose (fun x y=> (division_rules x y).1)
theorem modded : Figure r (fun i=> a i%b i) :=
  lift2 u v polyND.sndCompose (fun x y=> (division_rules x y).2)
theorem compare_ :
    Classified r (fun i=> a i < b i) := by
  obtain ⟨x,h,e⟩:=u
  obtain ⟨y,t,g⟩:=v
  refine ⟨fun i=>decide (a i< b i),?_,by simp⟩
  have t := (h.pair t).thenDo ltPoly
  simpa only [lt_r,e,g] using t
theorem variant {d:I→Prop} [DecidablePred d] (h:Classified r d) :
    Figure r (fun i=> if d i then a i else b i) := by
  obtain ⟨x,t,e⟩:=u; obtain ⟨y,q,v⟩ := v; obtain ⟨k,L,C⟩ := h
  have Z := (L.pair (t.pair q)).ez (condition (X:=Bool×Word×Word) Prod.fst (fun x=>x.2.1) (fun x=>x.2.2) (by fun_prop) (by fun_prop) (by fun_prop))
  refine ⟨_,Z,?_⟩
  intro i; specialize C i; cases h:k i <;> simp_all
omit v
theorem rooted : Figure r (fun i=>(a i).sqrt) :=
  lift1 u rescuePoly rescued
theorem repeated (h: Realizes r b) :
    Figure r (fun i=> a i ^ b i) := by
  obtain ⟨x,k,e⟩ := u
  exact ⟨_,(k.pair (g:=x) (f:=fun i=>box (b i)) h).thenDo firesPoly,
    fun i=>by dsimp only; rw [fires_r,e,tally_length]⟩

theorem short_log : Realizes r (fun i=> Nat.clog 2 (a i)) := by
  obtain ⟨x,h,e⟩:=u
  have t := h.thenDo lightPoly
  simpa only [light_v,e,Realizes,Function.comp_def,box] using t

theorem pay (e: Dom r.scale a) :
    Realizes r a := by
  obtain ⟨x,h,t⟩ := u
  have z : r.Small (send ∘ x) := h
  have Z := z.extent.add e
  have Y := rice.on x
  simp only [t] at Y
  exact z.chain ⟨_,Z,Y⟩

theorem write (v:Realizes r b) :
    r.Has (fun i=> short (b i) (a i)) := by
  obtain ⟨x,h,t⟩ := u
  have e := (h.pair (f:=fun i=>box (b i)) v)
    |>.ez (Easy.exchange.compose (easy_resize Easy.identity))
  have q (i:I) : (resize ((x i,box (b i)).swap))= short (b i) (a i) :=
    word_inject _ _ (by rw [short_length]; exact sized_length ..) (by rw [value_short]; exact (sized_low (b i) (x i)).trans (by rw [t]))
  simpa only [id_eq,q] using e

end Figure
end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Grid_Signs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Code Bits Iter
def tag (s : Sign) : ℤ := bif s then -1 else 1
def whole (s : S) : ℤ := tag s.1 * value s.2

def takePlus (a : S×S) : S :=
  (a.1.1, Bits.add (a.1.2,a.2.2))
def takeSub (x : S × S) : S :=
  (x.1.1,(Bits.sub (x.1.2,x.2.2)).1)
def borrow (x:S×S) := more (x.2.2,x.1.2)
def minusMax (x:S×S) :=
    bif borrow x then takeSub x.swap else takeSub x
def plus (x:S×S) :=
  bif decide (x.1.1=x.2.1) then takePlus x else minusMax x

end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Grid_Tax
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Code Bits

variable {I : Type}

variable {A Q Z H : Type} {x : I→ A} {s : I→ℕ} [Codec A] [Codec H] [Codec Q] [Codec Z]
def signX (x : Sign × Sign) := xor x.1 x.2
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Brief_Mantissa
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Polynomial-sized signed integer code -/
namespace Brief
open Code Carry Grid Bits Staff Strip

def times (x:S×S):S := (signX (x.1.1,x.2.1), Carry.times0 (x.1.2,x.2.2))
@[fun_prop] theorem timeP : Poly times := by
  unfold times
  have T := (Easy.finite Grid.signX).poly
  fun_prop
end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Prog_Compile
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Prog

variable {A : Type} [Fintype A]

abbrev Loc (A : Type) := Scope A × Prog A

/-- All program points used in a compilation. -/
noncomputable def sites (Γ : Scope A) (c : Prog A) : List (Loc A) :=
  (Γ,c) :: match c with
  | .pass | .push _ _ | .pop _ | .again _ => []
  | .look _ f => options.flatMap (fun x => sites Γ (f x))
  | .join a b => sites Γ a ++ sites Γ b
  | .tie b => sites (b::Γ) b
termination_by structural c

theorem sites_self (c : Prog A) (Γ) : (Γ,c) ∈ sites Γ c := by rw [sites.eq_def]; simp

variable (U : List (Loc A))

/-- Register 0 always present for the final interface. -/
def touched : Prog A → ℕ
  | .push i _ | .pop i | .look i _ => i
  | _ => 0

def used : List ℕ := 0 :: U.map (fun p => touched p.2)

abbrev Ptr := {p : Loc A // p ∈ U}
abbrev Idx := {i : ℕ // i ∈ used U}

/-- None in the pc type = return; none in stack index type = return-address stack. -/
abbrev Pc := Option (Ptr U)
abbrev Ix := Option (Idx U)
abbrev Sym := Sum A (Ptr U)

section
open Classical
noncomputable def pc (Γ : Scope A) (c : Prog A) : Pc U :=
  if h : (Γ,c) ∈ U then some ⟨(Γ,c),h⟩ else none

def ix (i : ℕ) : Idx U :=
  if h : i ∈ used U then ⟨i,h⟩ else ⟨0, by simp [used]⟩

noncomputable def compile : SM.Rule (Sym U) (Pc U) (Ix U) :=
  let go (q : Pc U) : Option ((Pc U) × ((Ix U) → SM.Action (Sym U))) :=
    some (q, fun _ => .skip)
  let act (k : Ix U) (a : SM.Action (Sym U)) (q : Pc U) :=
    some (q, Function.update (fun (_ : Ix U) => (SM.Action.skip : SM.Action (Sym U))) k a)
  fun q stk => match q with
  | none =>
    match stk none with
    | some (.inr p) => act none .pop (some p)
    | _ => none
  | some p =>
    let Γ := p.val.1; match p.val.2 with
    | .pass => go none
    | .push i v => act (some (ix U i)) (.push (.inl v)) none
    | .pop i => act (some (ix U i)) .pop none
    | .look i f =>
      match stk (some (ix U i)) with
      | none => go (pc U Γ (f none))
      | some (.inl v) => go (pc U Γ (f (some v)))
      | _ => none
    | .join a b =>
      match pc U Γ b with
      | none => none
      | some p' => act none (.push (.inr p')) (pc U Γ a)
    | .tie a => go (pc U (a::Γ) a)
    | .again i =>
      match Γ[i]? with
      | some a => go (pc U (Γ.drop i) a)
      | none => none
end

def machine (q : Pc U) (r : Reg A) (c : List (Ptr U)) : SM.Config (Sym U) (Pc U) (Ix U) :=
  ⟨q, fun
    | none => c.map Sum.inr
    | some i => (r i.val).map Sum.inl⟩

def Good (Γ : Scope A) (c : Prog A) : Prop := sites Γ c ⊆ U

def Above (Γ : Scope A) : Prop := ∀ i a, Γ[i]? = some a → Good U (Γ.drop i) a

end Prog

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Interface
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

deriving instance Fintype for Ltr

end Interface

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_NetworkKernel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placed local kernels of a wire network

Equation (7.1) of *VP and VNP differ over every field* sums over motif choices
and then over one shared assignment per edge of the chosen output network.
A choice determines the topology, the widths, and the placement of whole old
vertex factors. Contracting the expansion against arbitrary factors only
requires independent old half-wire indices inside each new site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

open WireTensor

variable {k : Type*} [CommSemiring k]

/-- Whole local factors, evaluated at a fixed choice of any external indices. -/
abbrev Factors (k : Type*) (N : Network) := ∀ u, N.Half u → k

open scoped Classical in
/-- Contract the wire equalities with arbitrary local factors. -/
noncomputable def contract (N : Network) (F : Factors k N) : k :=
  ∑ a : (u : N.Site) → N.Half u, (∏ u, F u (a u)) * N.coeff a

open scoped Classical in
/-- In a contraction against wire equalities, one common value per edge
suffices. -/
theorem contract_edgeSum (N : Network) (F : Factors k N) :
    contract N F = ∑ z : (e : N.Edge) → N.Payload e, ∏ u, F u (edgeAssignment N.src N.dst z u) :=
  applyLocal_wireNetwork N.src N.dst N.Payload (fun u (_ : Unit) z ↦ F u z) (fun _ ↦ ())

open scoped Classical in
/-- Only the original factors placed at this site enter its local product. -/
noncomputable def Term.placedProduct {N : Network} (t : Term k N) (F : Factors k N)
    (v : t.output.Site) (a : Placed t.place N.Half v) : k :=
  ∏ u, if h : v = t.place u then F u (a u h) else 1

theorem Term.prod_placedProduct {N : Network} (t : Term k N) (F : Factors k N)
    (a : ∀ u, N.Half u) :
    (∏ v, t.placedProduct F v (fun u _ ↦ a u)) = ∏ u, F u (a u) := by
  classical
  simp only [Term.placedProduct]
  rw [Finset.prod_comm]
  simp

open scoped Classical in
/-- The new local vertex factor obtained by summing the old half-wire indices
at this site. The same kernel applies when the old factors carry free indices. -/
noncomputable def Term.push {N : Network} (t : Term k N) (F : Factors k N) :
    Factors k t.output := fun v z ↦
  ∑ a : Placed t.place N.Half v, t.placedProduct F v a * t.kernel v a z

open scoped Classical in
/-- A single placed kernel contracts locally against the complete old factors. -/
theorem Term.contract_value {N : Network} (t : Term k N) (F : Factors k N) :
    (∑ a : (u : N.Site) → N.Half u, (∏ u, F u (a u)) * t.value a) =
      contract t.output (t.push F) := by
  simp only [Term.value_eq_edgeSum, Finset.mul_sum, contract_edgeSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Term.push, Fintype.prod_sum]
  apply Fintype.sum_equiv (placedAssignmentEquiv t.place N.Half)
  intro a
  simp only [Finset.prod_mul_distrib, placedAssignmentEquiv, Equiv.coe_fn_mk,
    Term.prod_placedProduct]

open scoped Classical in
/-- Substitution of a kernel expansion preserves the contraction of an
arbitrary old network over the coefficient semiring. -/
theorem Step.contract_eq_sum {N : Network} (s : Step k N) (F : Factors k N) :
    contract N F = ∑ i, contract (s.term i).output ((s.term i).push F) := by
  simp only [contract, s.exact_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (s.term i).contract_value F


/-- Finite branch-dependent iteration of substeps. A branch can use a
different continuation for each selected term. -/
inductive History (k : Type*) [CommSemiring k] : Network → Type _
  | stop {N} : History k N
  | branch {N} (step : Step k N) (tail : ∀ i, History k (step.term i).output) : History k N

end NetworkKernel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CNFNetwork
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

abbrev Occ := (c : ↥F) × ↥c.val
def varOf (p : Occ F) := p.2.val.variable
abbrev Fiber (v : Fin n) := {p : Occ F // varOf F p = v}
abbrev Slot := (v : Fin n) × Option (Fiber F v)
abbrev Site := Slot F ⊕ ↥F
abbrev Wire := Slot F ⊕ Occ F

def atOcc (p : Occ F) : Slot F := ⟨varOf F p,some ⟨p,rfl⟩⟩

/-- Literal code followed by the clause key uniquely names a literal occurrence. -/
def occKey : Occ F ↪ List ℕ where
  toFun p := Encoding.literalCode p.2.val :: Encoding.clauseNumbers p.1.val
  inj' := by
    rintro ⟨c,l⟩ ⟨b,s⟩ eq
    obtain ⟨lit,cl⟩ := List.cons.inj eq
    have same : c = b := Subtype.ext (Encoding.clauseNumbers_injective cl)
    subst b
    exact congrArg (Sigma.mk c) (Subtype.ext (Encoding.literalCode_injective lit))

def slotKey : Slot F ↪ List ℕ where
  toFun s := s.1.val :: s.2.elim [] (fun p => 0 :: occKey F p.val)
  inj' := by
    rintro ⟨v,x⟩ ⟨u,y⟩ eq
    obtain ⟨vu,xy⟩ := List.cons.inj eq
    obtain rfl := Fin.ext vu
    apply congrArg (Sigma.mk v)
    cases x <;> cases y <;> simp_all [(occKey F).injective.eq_iff]
    exact Subtype.ext xy

/-- Restrict the concrete slot key to one variable's cyclic equality wire. -/
def variableKey (v : Fin n) : Option (Fiber F v) ↪ List ℕ where
  toFun s := slotKey F ⟨v,s⟩
  inj' := fun _ _ h => Sigma.mk.inj_iff.mp ((slotKey F).injective h) |>.2 |> eq_of_heq

def slotIndex (v : Fin n) : Option (Fiber F v) ≃ Fin (Fintype.card (Fiber F v)+1) :=
  (FormulaRanks.ordinal (variableKey F v)).trans (finCongr Fintype.card_option)

def next : Slot F ≃ Slot F := Equiv.sigmaCongrRight fun v =>
  ((slotIndex F v).trans (finRotate _)).trans (slotIndex F v).symm

def src : Wire F → Site F
  | .inl s => .inl s
  | .inr p => .inl (atOcc F p)

def dst : Wire F → Site F
  | .inl s => .inl (next F s)
  | .inr p => .inr p.1

def network : NetworkKernel.Network where
  Site := Site F
  Edge := Wire F
  siteFintype := inferInstance
  edgeFintype := inferInstance
  src := src F
  dst := dst F
  Payload _ := Bool
  payloadFintype _ := inferInstance

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CNFVolume
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Degree and sparse volume of the formula network -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT Finset
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} (F : SAT.CNF (Fin n))

theorem atOcc_injective : Function.Injective (atOcc F) := by
  intro p q eq
  have read := congrArg (fun s : Slot F => s.2.map Subtype.val) eq
  exact Option.some.inj read

/-- Both ends of the root loop of an unused variable count as incidences. -/
theorem degree_le_three (width : SAT.WidthAtMost 3 F) (v : Site F) :
    (univ.filter fun e => src F e = v).card + (univ.filter fun e => dst F e = v).card ≤ 3 := by
  have count (f : Wire F → Site F) :
      (univ.filter fun i => f i = v).card = ∑ i, if f i = v then 1 else 0 := by simp
  rw [count,count,Fintype.sum_sum_type,Fintype.sum_sum_type]
  cases v with
  | inl s =>
    have out := one_fiber _ (atOcc_injective F) s
    have inc := one_fiber _ (next F).injective s
    simp only [src,dst,Sum.inl.injEq,reduceCtorEq,ite_false, if_false,sum_const_zero,sum_ite_eq',
      mem_univ,ite_true, if_true,sum_boole, Nat.cast_id,add_zero]
    convert! (Nat.add_le_add (Nat.add_le_add (le_refl 1) out) inc) using 1
    all_goals try with_reducible_and_instances rfl
    congr!
  | inr c =>
    simp only [src,dst,reduceCtorEq,ite_false, if_false,sum_const_zero,zero_add,Sum.inr.injEq]
    rw [Fintype.sum_sigma]
    rw [sum_eq_single c]
    · simpa using width c.val c.property
    · intro c' _ ne
      simp [ne]
    · simp

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Beneš routing for controlled local address permutations

The network uses a fixed sequence of target positions for each block width. At a switch
only the target changes, by XOR with a function of the remaining bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open Finset

section Tape

open IntegerMultiplication.Code
variable {V : Type} [Codec V] [DecidableEq V] (v₀ : V)
  (eqCost : Poly (fun t : V × V => decide (t.1 = t.2)))

abbrev Triple (V : Type*) := V × V × Bool

def asEq (x : Triple V) : Equation V := ⟨x.1,x.2.1,x.2.2⟩

/-- Input and output table rows, with the pin's low bit stored separately. -/
abbrev Entry (A : Type) := (Bool × A) × (Bool × A)

def equationRow (row : Entry V) : Triple (Bool × V) :=
  ((false,row.1.2), (true,row.2.2), row.1.1 ^^ row.2.1)

/-- Polynomial-time tape program for preparing switch colors from a list of forward table
entries. The labels consist of one Boolean lane number and one encoded port index. -/
def prepareControls (x : List (Entry V)) : Labels (Bool × V) :=
  compileEquations ((x.map equationRow).map asEq) (initialLabels (x.map Prod.fst))

end Tape
end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesRaw
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Word-table operations for one Beneš node -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes

/-- Separate the switch bit from the remaining port address. -/
def unconsRow (x : List Bool × List Bool) : Entry (List Bool) :=
  ((x.1.headD false, x.1.tail), (x.2.headD false, x.2.tail))

def rawLabels (t : RawTable) : Labels (Bool × List Bool) :=
  prepareControls (t.map unconsRow)

/-- Strip the switched bit from both addresses of the rows selected for a lane. -/
def childTable (t : RawTable) (b : Bool) : RawTable :=
  (t.filter (fun row => decide (((row.1.headD false) ^^
      (label (rawLabels t) (false,row.1.tail)).2) = b))).map (fun row => (row.1.tail,row.2.tail))

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesCompiler
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniformly charged preparation of the Beneš switch tables

A switch is located by a depth, the bits above it and the remaining bits below it.
Descend along those upper bits, recomputing only the requested child subtable. Subtables
never grow. This bounds the complete traversal by one polynomial with fixed exponent,
independently of depth. Enumerating all addresses and depths then gives all switch
decisions in both halves of the network.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication.Code

def descend (t : RawTable) (path : Key) := path.foldl childTable t

/-- At the requested depth, read the input-side and output-side switches. -/
def decisions (input : (RawTable × Key) × Key) : Bool × Bool :=
  let L := rawLabels (descend input.1.1 input.1.2)
  ((label L (false,input.2)).2, (label L (true,input.2)).2)

/-- Full-address lookup row: the target at index `j` is skipped on both sides. -/
def switchRow (q : (RawTable × Tally) × Key) : Key × Bool × Bool :=
  (q.2, decisions ((q.1.1,q.2.take q.1.2.length), (q.2.drop q.1.2.length).tail))

/-- Tables for the two stages on axis `j` as a single list of address-indexed rows. -/
def switchLayer (inpt : RawTable × Tally) : List (Key × Bool × Bool) :=
  inpt.1.map fun row => switchRow (inpt,row.1)

/-- Entries are in depth order with each stage in the supplied table's input-address
order. The first switch column is used in ascending depth, the second in reverse. -/
def generateTables (inpt : Tally × RawTable) : List (List (Key × Bool × Bool)) :=
  (Iter.lineup inpt.1).map fun j => switchLayer (inpt.2,j)

@[simp] theorem generateTables_length (D : Tally) (t : RawTable) :
    (generateTables (D,t)).length = D.length := by simp [generateTables]

@[simp] theorem switchLayer_length (t : RawTable) (j : Tally) :
    (switchLayer (t,j)).length = t.length := by simp [switchLayer]

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded executions of burst RAM calls

The genuine interpreter follows a supplied sequence of binary choices and
answers external reads from memory. A processor in Lemma 10.1 instead guesses
each answer. The two executions agree exactly when all reads in its local
transcript have their prescribed values. Binary choices are retained even when
their two continuations coincide.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

/-- A small step in a call. `finish none` accepts and `finish (some s)`
returns the persistent state for the next call. -/
inductive CallAction (w : ℕ) (C : Type*)
  | localStep (next : C)
  | branch (next : Bool → C)
  | read (address : Word w) (next : Word w → C)
  | write (address value : Word w) (next : C)
  | finish (result : Option (Word w))
  | reject

/-- A burst-RAM call program with a private configuration type, an initializer from the
persistent word and a one-step instruction function. -/
structure Program (w : ℕ) (C : Type*) where
  /-- Private state is recreated from the persistent word on every call. -/
  start : Word w → C
  /-- Select the next call action from the current private configuration. -/
  step : C → CallAction w C

/-- A recorded private tick, binary branch choice, external read or external write. Both kinds
of probe carry the address and word value. -/
inductive Event (w : ℕ)
  | tick
  | choice (bit : Bool)
  | read (address value : Word w)
  | write (address value : Word w)
  deriving DecidableEq

/-- A single call's ordered event trace and its optional persistent word for the next call. -/
structure Report (w : ℕ) where
  /-- Chronological sequence of private ticks, branch choices and external probes during the
  call. -/
  events : List (Event w)
  /-- Persistent word returned to start another call, or `none` when the machine accepts and
  stops. -/
  result : Option (Word w)
  deriving DecidableEq

variable {w : ℕ} {C : Type*}

/-- Add an earlier event to the front of a call report. -/
def Report.prepend (e : Event w) (r : Report w) : Report w := ⟨e :: r.events, r.result⟩

/-- Set the addressed external word to the supplied value and preserve all other addresses. -/
def writeMemory (m : Memory w) (a v : Word w) : Memory w :=
  fun i => if i = a.val then v else m i

/-- Apply one event to external memory, storing the supplied value on a write and preserving
memory for every other event. -/
def update (m : Memory w) : Event w → Memory w
  | .write a v => writeMemory m a v
  | _ => m

/-- External memory after applying the writes in a chronological list of events. -/
def after (m : Memory w) (events : List (Event w)) : Memory w := events.foldl update m

/-- Extract the binary branch outcomes in order from a call's event trace. -/
def choiceBits : List (Event w) → List Bool
  | [] => []
  | .choice b :: es => b :: choiceBits es
  | _ :: es => choiceBits es

/-- Native execution. Unused choice bits, a rejecting halt, and exhausted
instruction fuel all reject. The exact-use convention gives a unique encoding
of each branch path. -/
def execute (P : Program w C) : ℕ → C → Memory w → List Bool → Option (Report w)
  | 0, _, _, _ => none
  | f + 1, c, m, bits =>
    match P.step c with
    | .localStep c' => (execute P f c' m bits).map (Report.prepend .tick)
    | .branch next =>
      match bits with
      | [] => none
      | b :: bs => (execute P f (next b) m bs).map (Report.prepend (.choice b))
    | .read a next =>
      (execute P f (next (m a.val)) m bits).map (Report.prepend (.read a (m a.val)))
    | .write a v c' =>
      (execute P f c' (writeMemory m a v) bits).map (Report.prepend (.write a v))
    | .finish r => if bits = [] then some ⟨[], r⟩ else none
    | .reject => none

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMRecords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological probe records of a burst RAM execution

In Lemma 10.1 each external read or write emits a five-word record, carrying
its call's starting cost and its ordinal among the probes of that call.
Internal steps and binary choices produce no records. These timestamps are
strictly increasing, and the record-level memory checks recover the read
semantics of the original events.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory

variable {w : ℕ}

/-- The number of external word probes made by the events. -/
def countProbes : List (Event w) → ℕ
  | [] => 0
  | .read _ _ :: es | .write _ _ :: es => 1 + countProbes es
  | _ :: es => countProbes es

/-- Number of external read and write events in this call report. -/
def Report.probes (r : Report w) : ℕ := countProbes r.events

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IncidenceRouting
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

abbrev End := Wire F ⊕ Wire F
def host : End F → Site F := Sum.elim (src F) (dst F)

theorem ends_per_site (width : SAT.WidthAtMost 3 F) (v : Site F) :
    Fintype.card {e // host F e = v} ≤ 3 := by
  have count : (∑ e : End F, if host F e = v then 1 else 0) ≤ 3 := by
    rw [Fintype.sum_sum_type]
    change (∑ e, if src F e = v then (1:ℕ) else 0) + (∑ e, if dst F e = v then 1 else 0) ≤ 3
    simpa only [sum_boole,Nat.cast_id] using degree_le_three F width v
  simpa [Fintype.card_subtype] using count

def siteKey : Site F ↪ List ℕ := sumKey (slotKey F)
  ⟨fun c => Encoding.clauseNumbers c.val,fun _ _ h => Subtype.ext (Encoding.clauseNumbers_injective h)⟩

def endKey : End F ↪ List ℕ :=
  let wire := sumKey (slotKey F) (occKey F)
  sumKey wire wire

def bitsAt {α : Type} [Fintype α] (key : α ↪ List ℕ) {k : ℕ} (h : Fintype.card α ≤ 2^k) :
    α ↪ _root_.OAI.Computability.NearSquareRoot.Benes.Word k := (FormulaRanks.ordinal key).toEmbedding.trans
      ((Fin.castLEEmb h).trans (VPVNP.RAMSerialization.wordBits k).toEmbedding)

def siteCode {k : ℕ} (fit : Fintype.card (Site F) ≤ 2^k) : Site F ↪ _root_.OAI.Computability.NearSquareRoot.Benes.Word k :=
  bitsAt (siteKey F) fit

/-- Number each site and each of its used ports independently. -/
def addresses {k : ℕ} (fit : Fintype.card (Site F) ≤ 2^k) (width : SAT.WidthAtMost 3 F) :
    End F ↪ _root_.OAI.Computability.NearSquareRoot.Benes.Word (k+2) :=
  let site := siteCode F fit
  let port (v : Site F) : {e // host F e = v} ↪ _root_.OAI.Computability.NearSquareRoot.Benes.Word 2 := bitsAt
    ((Function.Embedding.subtype _).trans (endKey F)) ((ends_per_site F width v).trans (by decide))
  let packed : End F ↪ _root_.OAI.Computability.NearSquareRoot.Benes.Word k × _root_.OAI.Computability.NearSquareRoot.Benes.Word 2 := {
    toFun e := (site (host F e), port (host F e) ⟨e,rfl⟩)
    inj' := by
      intro x y eq
      obtain ⟨hx,px⟩ := Prod.mk.inj eq
      have hosts := site.injective hx
      have py : port (host F x) ⟨x,rfl⟩ = port (host F x) ⟨y,hosts.symm⟩ := by
        convert! px using 1
        all_goals try with_reducible_and_instances rfl
        generalize host F x = v at hosts ⊢
        subst v
        rfl
      exact congrArg Subtype.val ((port _).injective py) }
  packed.trans (Fin.appendEquiv k 2).toEmbedding

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesRead
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged switch-bit lookup in the emitted Beneš tables

The program selects a layer by its unary depth, then looks up the current bit
string in that layer. An absent layer or address yields the clear control bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication.Code

/-- The encoded input contains the emitted tables, the side, the depth and the address. -/
def switchBit (q : SwitchTables × Bool × Tally × List Bool) : Bool :=
  let s := (q.1[q.2.2.1.length]?.bind (fun l => l.lookup q.2.2.2)).getD (false,false)
  if q.2.1 then s.2 else s.1

end Benes

end NearSquareRoot
end Computability
end OAI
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

def withFlag (rows : RawTable) : Labels Key := rows.map fun (x,y) => (x,y,false)

/-- List missing endpoints as fixed points so the Beneš compiler gets a full
permutation table, including every inactive port. -/
def filledTable (q : RawTable × List Key) : RawTable :=
  q.2.map fun x => (x,(label (withFlag q.1) x).1)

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

abbrev Key := List Tally

def first (x : Key) : Tally := List.casesOn x [] fun a _ => a
def rest (x : Key) : Key := List.casesOn x [] fun _ l => l

def cmp : ℕ → Key × Key → Bool
  | 0, _ => false
  | d+1, (x,y) =>
    bif Iter.small (first x,first y) then true else
      bif Iter.small (first y,first x) then false else cmp d (rest x,rest y)

def sameKey (d : ℕ) (q : Key × Key) := !(cmp d q || cmp d q.swap)

def countKeys (d : ℕ) (q : Key × List Key) : Tally :=
  (q.2.map fun x => bif cmp d (x,q.1) then [()] else []).flatten

end OAI.Computability.MultitapeWeakETH.FormulaRanks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SyntaxProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged formula-site and signed-end key generation -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication IntegerMultiplication.Code
open FormulaRanks

abbrev Body := List _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key
abbrev Input := Tally × Body

def occurrenceKeys (cs : Body) : Body := cs.flatMap fun c => c.map (· :: c)

def predecessor (w : Tally) : Tally := List.casesOn w [] fun _ t => t

def variableDigit (x : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) : Tally :=
  () :: (Carry.half (predecessor (x.headD []))).1

def asSlot (x : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key := variableDigit x :: [()] :: x

def slotKeys (q : Input) : Body :=
  ((Iter.lineup q.1).map fun v => [() :: v]) ++ (occurrenceKeys q.2).map asSlot

def join (p : Body × Body) : Body :=
  p.1.map ([()] :: ·) ++ p.2.map ([(),()] :: ·)

def sites (q : Input) : Body := join (slotKeys q,q.2)
def wires (q : Input) : Body := join (slotKeys q,occurrenceKeys q.2)
def ends (q : Input) : Body := join (wires q,wires q)

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CyclicKeys
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the next equality-wire address by a bounded-key scan -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication.Code FormulaRanks
open scoped Classical
noncomputable section

/-- Keep keys whose predicate holds with the supplied common argument. -/
def selectWith {A : Type} (test : A × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key → Bool) (p : A × Body) : Body :=
  p.2.filter fun x => test (p.1,x)

def sameVariable (q : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) :=
  decide ((q.1.headD []).length = (q.2.headD []).length)

def variableSlots := selectWith sameVariable

def nextRank (q : Tally × Body) : Tally :=
  bif Iter.small (()::q.1,q.2) then ()::q.1 else []

def matchesRank (d : ℕ) (q : (Tally × Body) × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) :=
  decide ((countKeys d (q.2,q.1.2)).length = q.1.1.length)

def advance (q : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key × Body) : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key :=
  let xs := variableSlots q
  let i := nextRank (countKeys 6 (q.1,xs),xs)
  (selectWith (matchesRank 6) ((i,xs),xs)).headD []

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMChoices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

/-- The classifier, scratch address and successor state are computed from the public
position. This call takes one instruction at an unselected cell and three at an owner. -/
def cellCall (own : Bool) (addr next : Word w) (bitWord : Bool → Word w) : Program w CellControl where
  start _ := .visit
  step
    | .visit => if own then .branch CellControl.emit else .finish (some next)
    | .emit b => .write addr (bitWord b) .done
    | .done => .finish (some next)

@[simp] theorem execute_cell_owner (addr next : Word w) (bitWord : Bool → Word w)
    (m : Memory w) (b : Bool) :
    execute (cellCall true addr next bitWord) 3 .visit m [b] =
      some ⟨[.choice b, .write addr (bitWord b)], some next⟩ := rfl

@[simp] theorem execute_cell_skip (addr next : Word w) (bitWord : Bool → Word w) (m : Memory w) :
    execute (cellCall false addr next bitWord) 3 .visit m [] = some ⟨[], some next⟩ := rfl

/-- Each selected position receives its prescribed word, independent of old scratch contents. -/
def store (addr : Fin N ↪ Word w) (values : Fin N → Word w) :
    List (Fin N) → Memory w → Memory w
  | [], m => m
  | i :: cells, m => store addr values cells (writeMemory m (addr i) (values i))

/-- A contiguous rectangular scratch region following the headers. -/
def scratchAddress (base : ℕ) (fit : base + N ≤ 2 ^ w) : Fin N ↪ Word w where
  toFun i := ⟨base + i.val, (Nat.add_lt_add_left i.isLt base).trans_le fit⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMRecordOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Deterministic comparison of complete RAM record slots

The sorting network moves a whole five-word record at each comparison.
The address and timestamp decide the primary order. When keys tie, the
kind and value distinguish the remaining payload using fields already in
the record. The unique empty slot sorts after every nonempty one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMMemory

variable {Word : Type*}

/-- Physical record with the network's deterministic total order. -/
structure OrderedSlot (Word : Type*) where
  /-- Optional memory record at a sorting wire, with the empty option representing a padding
  slot. -/
  record : Option (Record Word)

end RAMMemory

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

/-- Native execution of consecutive calls. Each entry supplies just the branch
choices of that call. After a halt a further call rejects. -/
def runSegment (P : Program w C) (fuel : ℕ) :
    Option (Word w) → Memory w → List (List Bool) → Option (List (Report w))
  | _, _, [] => some []
  | none, _, _ :: _ => none
  | some state, m, bs :: more =>
    match execute P fuel (P.start state) m bs with
    | none => none
    | some r => (runSegment P fuel r.result (after m r.events) more).map (r :: ·)

/-- The persistent state after a sequence of reports, given by the last report's result or the
incoming state for an empty sequence. -/
def endState : Option (Word w) → List (Report w) → Option (Word w)
  | s, [] => s
  | _, r :: rest => endState r.result rest

/-- Concatenate all calls' events in execution order for replay against external memory. -/
def eventLog (rs : List (Report w)) : List (Event w) := rs.flatMap Report.events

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

/-- The status and persistent state form a tagged option. A halted state has
one representation, independently of the last persistent word. -/
@[ext] structure Cut (w : ℕ) where
  /-- Cumulative cost of the computation up to this boundary between site segments. -/
  cost : ℕ
  /-- Persistent state at the cut while the computation is running, or the empty option after
  an accepting halt. -/
  state : Option (Word w)
  deriving DecidableEq

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary programs for the burst RAM

A fixed finite instruction table and finite public constants specify the private
word computation of a call in Lemma 10.1. Register operands and instruction
destinations are bounded indices into the fixed machine. Private and external
addresses are full words. Private memory and registers start at zero on each
call, while the persistent input is separately available to its instructions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.PrivateRAM

open VPVNP.BurstRAM

variable {w p r k : ℕ}

/-- Interpret one instruction as a local step, binary choice, external memory probe, return of
a persistent word, accepting halt, or rejection. -/
def Instr.run (i : Instr w p r k) (pub : Fin k → Word w) (c : Config w p r) :
    CallAction w (Config w p r) :=
  match i with
  | .constant dst v next => .localStep (c.put next dst v)
  | .publicWord dst j next => .localStep (c.put next dst (pub j))
  | .stateWord dst next => .localStep (c.put next dst c.persistent)
  | .copy dst src next => .localStep (c.put next dst (c.reg src))
  | .binary op dst x y next => .localStep (c.put next dst (op.eval (c.reg x) (c.reg y)))
  | .loadPrivate dst addr next => .localStep (c.put next dst (c.privateMem (c.reg addr)))
  | .storePrivate addr src next => .localStep (c.store next (c.reg addr) (c.reg src))
  | .jumpEq x y yes no => .localStep {c with pc := if c.reg x = c.reg y then yes else no}
  | .jumpLt x y yes no => .localStep {c with pc := if c.reg x < c.reg y then yes else no}
  | .choose yes no => .branch fun b => {c with pc := if b then yes else no}
  | .readExternal dst addr next => .read (c.reg addr) fun v => c.put next dst v
  | .writeExternal addr src next => .write (c.reg addr) (c.reg src) {c with pc := next}
  | .returnState src => .finish (some (c.reg src))
  | .accept => .finish none
  | .reject => .reject

/-- Executable translation to the burst interpreter. Resetting the private
workspace is part of call entry in this machine model. -/
def Machine.program (M : Machine w p r k) : Program w (Config w p r) where
  start s := ⟨M.entry, s, fun _ => 0, fun _ => 0⟩
  step c := (M.code c.pc).run M.publicData c

end BurstRAM.PrivateRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedStackRAMCode
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Register, external-memory and event semantics of one line. -/
def Op.effect (pub : Fin k → Word w) (state : Word w) (op : Op r k)
    (regs : Regs w r) (mem : Memory w) : Option (Event w × Regs w r × Memory w) :=
  match op with
  | .constant dst v => some (.tick, Function.update regs dst (Fin.ofNat _ v.val), mem)
  | .publicWord dst i => some (.tick, Function.update regs dst (pub i), mem)
  | .stateWord dst => some (.tick, Function.update regs dst state, mem)
  | .copy dst src => some (.tick, Function.update regs dst (regs src), mem)
  | .binary op dst x y => some (.tick, Function.update regs dst (op.eval (regs x) (regs y)), mem)
  | .read dst a =>
    let v := mem (regs a).val
    some (.read (regs a) v, Function.update regs dst v, mem)
  | .write a s => some (.write (regs a) (regs s), regs, writeMemory mem (regs a) (regs s))
  | .guardEq x y => if regs x = regs y then some (.tick, regs, mem) else none
  | .guardLt x y => if regs x < regs y then some (.tick, regs, mem) else none

end PrimedStackRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMFlow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Structured finite jump tables for the auxiliary burst RAM

A straight-line instruction, a branch, a sequence and a loop all have
finite sets of instruction labels. A loop introduces one test and a back
edge to that test. Neither the width of a word nor the number of iterations
affects the table size. Compilation maps local labels to ordinary bounded
program counters of the fixed burst RAM template.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {r k : ℕ}

/-- Fixed program text. A test reads two register words. `branch` makes one
binary choice even when its two continuations have identical effects. -/
inductive Flow (r k : ℕ) where
  | line (op : Op r k)
  | seq (a b : Flow r k)
  | ifEq (lhs rhs : Fin r) (yes no : Flow r k)
  | ifLt (lhs rhs : Fin r) (yes no : Flow r k)
  | branch (yes no : Flow r k)
  | whileLt (lhs rhs : Fin r) (body : Flow r k)

namespace Flow

/-- Instruction addresses are local labels. `none` designates the common
exit and can later be linked to the next block or a return instruction. -/
inductive Jump (pc : Type) (r k : ℕ) where
  | line (op : Op r k) (next : pc)
  | ifEq (lhs rhs : Fin r) (yes no : pc)
  | ifLt (lhs rhs : Fin r) (yes no : pc)
  | branch (yes no : pc)

/-- Relabel the successor targets of a jump while preserving its instruction, operands and
choice branches. -/
def Jump.map {A B : Type} (f : A → B) : Jump A r k → Jump B r k
  | .line op next => .line op (f next)
  | .ifEq l q yes no => .ifEq l q (f yes) (f no)
  | .ifLt l q yes no => .ifLt l q (f yes) (f no)
  | .branch yes no => .branch (f yes) (f no)

theorem Jump.map_map {A B C : Type} (f : A → B) (g : B → C) (i : Jump A r k) :
    (i.map f).map g = i.map (g ∘ f) := by cases i <;> rfl

/-- Compile a jump with bounded program counters to a burst instruction, sending failed guards
to the supplied rejection address. -/
def Jump.emit {p : ℕ} (bad : Fin p) : Jump (Fin p) r k → Instr 2 p r k
  | .line op next => op.emit next bad
  | .ifEq l q yes no => .jumpEq l q yes no
  | .ifLt l q yes no => .jumpLt l q yes no
  | .branch yes no => .choose yes no

/-- Local program-counter type. In a compound block the sum tags identify
the instruction's enclosing branch, body or test. -/
def Label : Flow r k → Type
  | .line _ => Unit
  | .seq a b => a.Label ⊕ b.Label
  | .ifEq _ _ a b | .ifLt _ _ a b | .branch a b => Unit ⊕ (a.Label ⊕ b.Label)
  | .whileLt _ _ a => Unit ⊕ a.Label

/-- Number of labeled instructions in the structured program, counting the tests of branches
and loops. -/
def length : Flow r k → ℕ
  | .line _ => 1
  | .seq a b => a.length + b.length
  | .ifEq _ _ a b | .ifLt _ _ a b | .branch a b => 1 + (a.length + b.length)
  | .whileLt _ _ a => 1 + a.length

/-- Numerical labels for the fixed instruction table. -/
def labels : (a : Flow r k) → a.Label ≃ Fin a.length
  | .line _ => unitFin
  | .seq a b => ((labels a).sumCongr (labels b)).trans finSumFinEquiv
  | .ifEq _ _ a b | .ifLt _ _ a b | .branch a b =>
    (unitFin.sumCongr (((labels a).sumCongr (labels b)).trans finSumFinEquiv)).trans finSumFinEquiv
  | .whileLt _ _ a => (unitFin.sumCongr (labels a)).trans finSumFinEquiv

/-- First label executed when entering the structured control-flow program. -/
def entry : (a : Flow r k) → a.Label
  | .line _ => ()
  | .seq a _ => .inl a.entry
  | .ifEq .. | .ifLt .. | .branch .. | .whileLt .. => .inl ()

def branchCode {A B : Type} (test : Jump (Option (Unit ⊕ (A ⊕ B))) r k)
    (yes : A → Jump (Option A) r k) (no : B → Jump (Option B) r k) :
    Unit ⊕ (A ⊕ B) → Jump (Option (Unit ⊕ (A ⊕ B))) r k
  | .inl _ => test
  | .inr (.inl i) => (yes i).map (Option.map (Sum.inr ∘ Sum.inl))
  | .inr (.inr j) => (no j).map (Option.map (Sum.inr ∘ Sum.inr))

/-- The complete control graph. Body exits of a loop are wired back to its
test; exits of the first member of a sequence enter its second member. -/
def code : (a : Flow r k) → a.Label → Jump (Option a.Label) r k
  | .line op, _ => .line op none
  | .seq a b, .inl i => (code a i).map (link Sum.inl (some (.inr b.entry)))
  | .seq _ b, .inr j => (code b j).map (Option.map Sum.inr)
  | .ifEq l q a b, i =>
    branchCode (.ifEq l q (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry))))
      (code a) (code b) i
  | .ifLt l q a b, i =>
    branchCode (.ifLt l q (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry))))
      (code a) (code b) i
  | .branch a b, i =>
    branchCode (.branch (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry))))
      (code a) (code b) i
  | .whileLt l q body, .inl _ => .ifLt l q (some (.inr body.entry)) none
  | .whileLt _ _ body, .inr i => (code body i).map (link Sum.inr (some (.inl ())))

/-- Bounded counter of a real instruction label. -/
def pc (a : Flow r k) (i : a.Label) : Fin (a.length + 2) :=
  Fin.castAdd 2 (a.labels i)

/-- Program counter reserved for normal exit from the structured code. -/
def exitPC (a : Flow r k) : Fin (a.length + 2) := ⟨a.length, by omega⟩
/-- Program counter reserved for rejecting a failed guard in the structured code. -/
def rejectPC (a : Flow r k) : Fin (a.length + 2) := ⟨a.length+1, by omega⟩

/-- Translate an optional local successor to its compiled program counter, mapping the absent
successor to normal exit. -/
def target (a : Flow r k) : Option a.Label → Fin (a.length + 2)
  | none => a.exitPC
  | some i => a.pc i

/-- The table emits exactly one finite private-RAM instruction per label,
plus a normal exit and a rejecting exit. -/
def template (a : Flow r k) (result : Option (Fin r)) : Template (a.length+2) r k where
  literalWidth := 2
  entry := a.pc a.entry
  code i :=
    if h : i.val < a.length then
      ((a.code (a.labels.symm ⟨i.val,h⟩)).map a.target).emit a.rejectPC
    else if i = a.exitPC then (match result with | none => .accept | some reg => .returnState reg)
    else .reject

theorem template_at (a : Flow r k) (result : Option (Fin r)) (i : a.Label) :
    (a.template result).code (a.pc i) = ((a.code i).map a.target).emit a.rejectPC := by
  simp [template, pc, (a.labels i).isLt]

theorem template_exit (a : Flow r k) (result : Option (Fin r)) :
    (a.template result).code a.exitPC = (match result with | none => .accept | some j => .returnState j) := by
  simp [template, exitPC]

theorem template_reject (a : Flow r k) (result : Option (Fin r)) :
    (a.template result).code a.rejectPC = .reject := by
  simp [template, rejectPC, exitPC, Fin.ext_iff, show ¬ a.length+1 < a.length by omega]

/-- A block may occupy labels in a larger table. Its local normal and bad
exits need not be the enclosing table's own exits. -/
structure Linked {w p : ℕ} (M : Machine w p r k) (a : Flow r k)
    (label : a.Label → Fin p) (stop bad : Fin p) : Prop where
  atLabel : ∀ i, M.code (label i) =
    (((a.code i).map (fun t ↦ (t.map label).getD stop)).emit bad).resize w

theorem template_linked {w : ℕ} (a : Flow r k) (result : Option (Fin r)) (pub : Fin k → Word w) :
    Linked ((a.template result).instantiate w pub) a a.pc a.exitPC a.rejectPC := by
  constructor
  intro i
  change ((a.template result).code (a.pc i)).resize w = _
  rw [template_at]
  have htarget : a.target = fun t ↦ (t.map a.pc).getD a.exitPC := by funext t; cases t <;> rfl
  rw [htarget]
  rfl

theorem Linked.seqLeft {w p : ℕ} {M : Machine w p r k} {a b : Flow r k}
    {label : (a.seq b).Label → Fin p} {stop bad : Fin p}
    (h : Linked M (a.seq b) label stop bad) :
    Linked M a (label ∘ Sum.inl) (label (.inr b.entry)) bad := by
  constructor
  intro i
  change M.code (label (.inl i)) = _
  rw [h.atLabel (.inl i)]
  simp only [code, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

theorem Linked.seqRight {w p : ℕ} {M : Machine w p r k} {a b : Flow r k}
    {label : (a.seq b).Label → Fin p} {stop bad : Fin p}
    (h : Linked M (a.seq b) label stop bad) : Linked M b (label ∘ Sum.inr) stop bad := by
  constructor
  intro j
  change M.code (label (.inr j)) = _
  rw [h.atLabel (.inr j)]
  simp only [code, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

theorem Linked.loopBody {w p : ℕ} {M : Machine w p r k} {body : Flow r k} {l q : Fin r}
    {label : (Flow.whileLt l q body).Label → Fin p} {stop bad : Fin p}
    (h : Linked M (.whileLt l q body) label stop bad) :
    Linked M body (label ∘ Sum.inr) (label (.inl ())) bad := by
  constructor
  intro j
  change M.code (label (.inr j)) = _
  rw [h.atLabel (.inr j)]
  simp only [code, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

end Flow
end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMFlowRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Execution of a linked structured burst program

The interpreter for a finite control graph consumes one unit of fuel at
each label. Word operations use the native burst opcodes, and branches use
the supplied bit stream. The normal exit is a continuation, so the result
applies both to standalone calls and to blocks inside a larger program.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k : ℕ}

/-- Continuation at a label with its updated registers and memory and the
remaining branch bits. -/
abbrev Next (pc : Type) (w r : ℕ) :=
  pc → Regs w r → Memory w → List Bool → Option (Report w)

/-- Interpret a single labeled jump on the current registers, memory and choice stream, passing
the result to the selected continuation. -/
def Jump.run {pc : Type} (pub : Fin k → Word w) (state : Word w) (next : Next pc w r)
    (i : Jump pc r k) (rs : Regs w r) (m : Memory w) (bits : List Bool) : Option (Report w) :=
  match i with
  | .line op dst => (op.effect pub state rs m).bind fun (ev,rs',m') ↦
      (next dst rs' m' bits).map (Report.prepend ev)
  | .ifEq l q y n => (next (if rs l = rs q then y else n) rs m bits).map (Report.prepend .tick)
  | .ifLt l q y n => (next (if rs l < rs q then y else n) rs m bits).map (Report.prepend .tick)
  | .branch y n =>
    match bits with
    | [] => none
    | b :: bs => (next (if b then y else n) rs m bs).map (Report.prepend (.choice b))

theorem Jump.run_map {A B : Type} (f : A → B) (pub : Fin k → Word w) (state : Word w)
    (next : Next B w r) (i : Jump A r k) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    (i.map f).run pub state next rs m bits = i.run pub state (next ∘ f) rs m bits := by
  cases i with
  | line op dst => rfl
  | ifEq l q y n => by_cases h : rs l = rs q <;> simp [Jump.map, Jump.run, h]
  | ifLt l q y n => by_cases h : rs l < rs q <;> simp [Jump.map, Jump.run, h]
  | branch y n => cases bits with
    | nil => rfl
    | cons b bs => cases b <;> rfl

/-- Execute a subgraph with a continuation at its normal exit. -/
def run (a : PrimedInputRAM.Flow r k) (pub : Fin k → Word w) (state : Word w)
    (exit : ℕ → Regs w r → Memory w → List Bool → Option (Report w)) :
    ℕ → a.Label → Regs w r → Memory w → List Bool → Option (Report w)
  | 0, _, _, _, _ => none
  | fuel+1, i, rs, m, bits =>
    (a.code i).run pub state (fun t ↦ match t with
      | none => exit fuel
      | some j => run a pub state exit fuel j) rs m bits

theorem execute_bad {p : ℕ} (M : Machine w p r k) (bad : Fin p) (hb : M.code bad = .reject)
    (fuel : ℕ) (state : Word w) (rs : Regs w r) (priv : Word w → Word w) (m : Memory w)
    (bits : List Bool) :
    execute M.program fuel ⟨bad,state,rs,priv⟩ m bits = none := by
  cases fuel <;> simp [execute, Machine.program, hb, Instr.run]

theorem execute_jump {p : ℕ} (M : Machine w p r k) (j : Jump (Fin p) r k)
    (cur bad : Fin p) (hc : M.code cur = (j.emit bad).resize w) (hb : M.code bad = .reject)
    (fuel : ℕ) (state : Word w) (rs : Regs w r) (priv : Word w → Word w) (m : Memory w)
    (bits : List Bool) :
    execute M.program (fuel+1) ⟨cur,state,rs,priv⟩ m bits =
      j.run M.publicData state (fun q regs mem bs ↦ execute M.program fuel ⟨q,state,regs,priv⟩ mem bs)
        rs m bits := by
  cases j with
  | line op dst =>
    cases op <;> simp only [execute, Machine.program, hc, Jump.emit, Instr.resize, Jump.run,
      Op.emit, Op.effect, Instr.run, Config.put, Option.bind_some]
    all_goals split <;> simp_all
    all_goals exact execute_bad M bad hb fuel state rs priv m bits
  | ifEq l q y n | ifLt l q y n =>
    simp [execute, Machine.program, hc, Jump.emit, Instr.resize, Instr.run, Jump.run]
  | branch y n =>
    cases bits <;> simp [execute, Machine.program, hc, Jump.emit, Instr.resize, Instr.run, Jump.run]

/-- The compiled table and the named control graph have the same execution
on every fuel and branch stream, including rejected and unfinished calls. -/
theorem Linked.execute {p : ℕ} {M : Machine w p r k} {a : PrimedInputRAM.Flow r k}
    {label : a.Label → Fin p} {stop bad : Fin p} (hl : Linked M a label stop bad)
    (hb : M.code bad = .reject) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (i : a.Label) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    execute M.program fuel ⟨label i,state,rs,priv⟩ m bits =
      run a M.publicData state
        (fun left regs mem bs ↦ execute M.program left ⟨stop,state,regs,priv⟩ mem bs)
        fuel i rs m bits := by
  induction fuel generalizing i rs m bits with
  | zero => rfl
  | succ fuel ih =>
    rw [execute_jump M _ (label i) bad (hl.atLabel i) hb, Jump.run_map, run]
    congr 1
    funext t regs mem bs
    cases t with
    | none => rfl
    | some q => exact ih q regs mem bs

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMFlowLinks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linked conditionals and loop tests of the private RAM

Both arms of a conditional inherit its normal and rejecting exits. The guard executes
one native opcode, retaining all registers and memory. A deterministic guard emits
one tick, while a nondeterministic branch emits precisely the bit it consumes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k p : ℕ} {M : Machine w p r k} {a b : PrimedInputRAM.Flow r k}
  {l q : Fin r} {stop bad : Fin p}

theorem linkedArm {whole arm : PrimedInputRAM.Flow r k} {label : whole.Label → Fin p}
    (hl : Linked M whole label stop bad) (embed : arm.Label → whole.Label)
    (he : ∀ i, whole.code (embed i) = (arm.code i).map (Option.map embed)) :
    Linked M arm (label ∘ embed) stop bad := by
  constructor
  intro i
  change M.code (label (embed i)) = _
  rw [hl.atLabel, he, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

theorem Linked.ifEqYes {label : (Flow.ifEq l q a b).Label → Fin p}
    (hl : Linked M (.ifEq l q a b) label stop bad) :
    Linked M a (label ∘ Sum.inr ∘ Sum.inl) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.ifEqNo {label : (Flow.ifEq l q a b).Label → Fin p}
    (hl : Linked M (.ifEq l q a b) label stop bad) :
    Linked M b (label ∘ Sum.inr ∘ Sum.inr) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.ifLtYes {label : (Flow.ifLt l q a b).Label → Fin p}
    (hl : Linked M (.ifLt l q a b) label stop bad) :
    Linked M a (label ∘ Sum.inr ∘ Sum.inl) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.ifLtNo {label : (Flow.ifLt l q a b).Label → Fin p}
    (hl : Linked M (.ifLt l q a b) label stop bad) :
    Linked M b (label ∘ Sum.inr ∘ Sum.inr) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.branchYes {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) :
    Linked M a (label ∘ Sum.inr ∘ Sum.inl) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.branchNo {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) :
    Linked M b (label ∘ Sum.inr ∘ Sum.inr) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.execute_ifEq {label : (Flow.ifEq l q a b).Label → Fin p}
    (hl : Linked M (.ifEq l q a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m bits =
      (BurstRAM.execute M.program fuel ⟨if rs l = rs q then label (.inr (.inl a.entry))
        else label (.inr (.inr b.entry)),state,rs,priv⟩ m bits).map (Report.prepend .tick) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_ifLt {label : (Flow.ifLt l q a b).Label → Fin p}
    (hl : Linked M (.ifLt l q a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m bits =
      (BurstRAM.execute M.program fuel ⟨if rs l < rs q then label (.inr (.inl a.entry))
        else label (.inr (.inr b.entry)),state,rs,priv⟩ m bits).map (Report.prepend .tick) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_branch {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bit : Bool) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m (bit::bits) =
      (BurstRAM.execute M.program fuel ⟨if bit then label (.inr (.inl a.entry))
        else label (.inr (.inr b.entry)),state,rs,priv⟩ m bits).map (Report.prepend (.choice bit)) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_branch_nil {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m [] = none := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_whileLt {label : (Flow.whileLt l q a).Label → Fin p}
    (hl : Linked M (.whileLt l q a) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m bits =
      (BurstRAM.execute M.program fuel ⟨if rs l < rs q then label (.inr a.entry) else stop,
        state,rs,priv⟩ m bits).map (Report.prepend .tick) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMFlowEval
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite executions of structured burst-RAM code

A derivation records the successful elementary instructions of a block and its final
registers and memory. Every test contributes a tick, every binary choice retains its
bit, and every visit to a loop test is counted, including the final false test.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k p : ℕ}

/-- Fuel-free successful execution of structured code. A derivation is finite even when
the program contains a loop. The event-list length is its exact number of instructions. -/
inductive Exec (pub : Fin k → Word w) (state : Word w) :
    PrimedInputRAM.Flow r k → Regs w r → Memory w → List (Event w) → Regs w r → Memory w → Prop
  | line {op rs m e rs' m'} (h : op.effect pub state rs m = some (e, rs', m')) :
      Exec pub state (.line op) rs m [e] rs' m'
  | seq {a b rs m es r₁ m₁ fs r₂ m₂}
      (first : Exec pub state a rs m es r₁ m₁) (last : Exec pub state b r₁ m₁ fs r₂ m₂) :
      Exec pub state (.seq a b) rs m (es ++ fs) r₂ m₂
  | ifEqYes {l q a b rs m es rs' m'} (test : rs l = rs q)
      (body : Exec pub state a rs m es rs' m') : Exec pub state (.ifEq l q a b) rs m (.tick :: es) rs' m'
  | ifEqNo {l q a b rs m es rs' m'} (test : rs l ≠ rs q)
      (body : Exec pub state b rs m es rs' m') : Exec pub state (.ifEq l q a b) rs m (.tick :: es) rs' m'
  | ifLtYes {l q a b rs m es rs' m'} (test : rs l < rs q)
      (body : Exec pub state a rs m es rs' m') : Exec pub state (.ifLt l q a b) rs m (.tick :: es) rs' m'
  | ifLtNo {l q a b rs m es rs' m'} (test : ¬ rs l < rs q)
      (body : Exec pub state b rs m es rs' m') : Exec pub state (.ifLt l q a b) rs m (.tick :: es) rs' m'
  | branchYes {a b rs m es rs' m'} (body : Exec pub state a rs m es rs' m') :
      Exec pub state (.branch a b) rs m (.choice true :: es) rs' m'
  | branchNo {a b rs m es rs' m'} (body : Exec pub state b rs m es rs' m') :
      Exec pub state (.branch a b) rs m (.choice false :: es) rs' m'
  | whileDone {l q a rs m} (test : ¬ rs l < rs q) :
      Exec pub state (.whileLt l q a) rs m [.tick] rs m
  | whileStep {l q a rs m es r₁ m₁ fs r₂ m₂} (test : rs l < rs q)
      (body : Exec pub state a rs m es r₁ m₁)
      (rest : Exec pub state (.whileLt l q a) r₁ m₁ fs r₂ m₂) :
      Exec pub state (.whileLt l q a) rs m (.tick :: (es ++ fs)) r₂ m₂

theorem choiceBits_append (es fs : List (Event w)) :
    choiceBits (es ++ fs) = choiceBits es ++ choiceBits fs := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [choiceBits, ih]

/-- A successful straight-line opcode never consumes a binary branch bit. -/
theorem line_choices {op : Op r k} {pub : Fin k → Word w} {state : Word w}
    {rs : Regs w r} {m : Memory w} {e rs' m'} (h : op.effect pub state rs m = some (e, rs', m')) :
    choiceBits [e] = [] := by
  cases op <;> simp only [Op.effect, Option.some.injEq, Prod.mk.injEq] at h
  all_goals first | rw [← h.1]; rfl | split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals rw [← h.1]; rfl

/-- Attach the actual executed instruction events to the report of the continuation. -/
def prependEvents (es : List (Event w)) (t : Report w) : Report w := ⟨es ++ t.events, t.result⟩

theorem line_execute {M : Machine w p r k} {op : Op r k} {label : (Flow.line op).Label → Fin p}
    {stop bad : Fin p} (hl : Linked M (.line op) label stop bad) (hb : M.code bad = .reject)
    {state : Word w} (priv : Word w → Word w) {rs m e rs' m'}
    (he : op.effect M.publicData state rs m = some (e,rs',m')) (fuel : ℕ) (bits : List Bool) :
    execute M.program ([e].length + fuel) ⟨label (Flow.line op).entry,state,rs,priv⟩ m (choiceBits [e] ++ bits) =
      (execute M.program fuel ⟨stop,state,rs',priv⟩ m' bits).map (prependEvents [e]) := by
  rw [line_choices he, List.nil_append, hl.execute hb state priv _ (Flow.line op).entry rs m bits]
  simp [run, code, Jump.run, he, Nat.one_add]
  rfl

theorem prepend_comp (e : Event w) (es : List (Event w)) :
    Report.prepend e ∘ prependEvents es = prependEvents (e :: es) := rfl

theorem prependEvents_comp (es fs : List (Event w)) :
    prependEvents es ∘ prependEvents fs = prependEvents (es ++ fs) := by
  funext t
  simp [prependEvents, List.append_assoc]

/-- A finite structured execution runs on the actual machine using exactly one fuel
unit per event. Its branch bits are the choices in the derivation. It transfers control
to the linked exit with the remaining fuel and bits and the updated registers and memory. -/
theorem Exec.execute {M : Machine w p r k} {a : PrimedInputRAM.Flow r k} {state : Word w}
    {rs m es rs' m'} (h : Exec M.publicData state a rs m es rs' m')
    {label : a.Label → Fin p} {stop bad : Fin p} (hl : Linked M a label stop bad)
    (hb : M.code bad = .reject) (priv : Word w → Word w) (fuel : ℕ) (bits : List Bool) :
    BurstRAM.execute M.program (es.length + fuel) ⟨label a.entry,state,rs,priv⟩ m
      (choiceBits es ++ bits) =
      (BurstRAM.execute M.program fuel ⟨stop,state,rs',priv⟩ m' bits).map (prependEvents es) := by
  induction h generalizing stop fuel bits with
  | line he => exact line_execute hl hb priv he fuel bits
  | @seq _ _ _ _ _ _ _ fs _ _ _ _ iha ihb =>
    have ha := iha hl.seqLeft (fs.length + fuel) (choiceBits fs ++ bits)
    have hlast := ihb hl.seqRight fuel bits
    simp only [entry, List.length_append, Nat.add_assoc, choiceBits_append, List.append_assoc]
    erw [ha, hlast, Option.map_map, prependEvents_comp]
  | ifEqYes ht _ ih | ifEqNo ht _ ih | ifLtYes ht _ ih | ifLtNo ht _ ih =>
    first | have hr := ih hl.ifEqYes fuel bits | have hr := ih hl.ifEqNo fuel bits
          | have hr := ih hl.ifLtYes fuel bits | have hr := ih hl.ifLtNo fuel bits
    dsimp only [Function.comp_def] at hr
    simp only [entry, List.length_cons, Nat.succ_add, choiceBits]
    first | rw [hl.execute_ifEq state priv _ _ _ _] | rw [hl.execute_ifLt state priv _ _ _ _]
    simp only [ht, ↓reduceIte]
    erw [hr, Option.map_map]
    rfl
  | branchYes _ ih | branchNo _ ih =>
    first | have hr := ih hl.branchYes fuel bits | have hr := ih hl.branchNo fuel bits
    dsimp only [Function.comp_def] at hr
    simp only [entry, List.length_cons, Nat.succ_add, choiceBits, List.cons_append]
    rw [hl.execute_branch state priv _ _ _ _ _]
    erw [hr, Option.map_map]
    rfl
  | whileDone ht =>
    simp only [entry, List.length_cons, List.length_nil, Nat.succ_add, Nat.zero_add, choiceBits,
      List.nil_append]
    rw [hl.execute_whileLt state priv _ _ _ _, ite_eq_right ht]
    rfl
  | @whileStep _ _ _ _ _ _ _ _ fs _ _ ht _ _ ihb ihr =>
    have hbdy := ihb hl.loopBody (fs.length + fuel) (choiceBits fs ++ bits)
    have hr := ihr hl fuel bits
    simp only [entry] at hr
    simp only [entry, List.length_cons, Nat.succ_add, List.length_append, Nat.add_assoc,
      choiceBits, choiceBits_append, List.append_assoc]
    erw [hl.execute_whileLt state priv _ _ _ _, ite_eq_left ht, hbdy, hr, Option.map_map,
      prepend_comp, Option.map_map, prependEvents_comp, List.cons_append]

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMOnce
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running acyclic opcode fragments of the input assembler

These fragments have no internal loop. A supplied Boolean controls any
explicit choice, and the returned event sequence records its occurrence.
The implementation below provides executable witnesses for structured
execution and a static instruction bound on every successful path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM PrimedStackRAM

variable {w r k : ℕ}

/-- The event trace, final registers and final memory produced by executing an acyclic code
fragment. -/
abbrev Effect (w r : ℕ) := List (Event w) × Regs w r × Memory w

def leading (e : Event w) (z : Effect w r) : Effect w r := (e :: z.1, z.2)

/-- Execute the branch selected by the register comparison. A loop requires
its own finite derivation and is excluded from this acyclic evaluator. -/
def once (pub : Fin k → Word w) (state : Word w) (bit : Bool) :
    PrimedInputRAM.Flow r k → Regs w r → Memory w → Option (Effect w r)
  | .line op, rs, m => (op.effect pub state rs m).map fun (e,rs',m') ↦ ([e],rs',m')
  | .seq a b, rs, m => do
    let (ea,ra,ma) ← once pub state bit a rs m
    let (eb,rb,mb) ← once pub state bit b ra ma
    return (ea++eb,rb,mb)
  | .ifEq l q yes no, rs, m =>
    if rs l = rs q then (once pub state bit yes rs m).map (leading .tick)
    else (once pub state bit no rs m).map (leading .tick)
  | .ifLt l q yes no, rs, m =>
    if rs l < rs q then (once pub state bit yes rs m).map (leading .tick)
    else (once pub state bit no rs m).map (leading .tick)
  | .branch yes no, rs, m =>
    if bit then (once pub state bit yes rs m).map (leading (.choice bit))
    else (once pub state bit no rs m).map (leading (.choice bit))
  | .whileLt .., _, _ => none

/-- The computed trace is a real finite execution and is bounded by the
static instruction count. -/
theorem once_sound (pub : Fin k → Word w) (state : Word w) (bit : Bool) (a : PrimedInputRAM.Flow r k)
    (rs : Regs w r) (m : Memory w) {es rs' m'}
    (he : once pub state bit a rs m = some (es,rs',m')) :
    Exec pub state a rs m es rs' m' ∧ es.length ≤ a.length := by
  induction a generalizing rs m es rs' m' with
  | line op =>
    obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := Option.map_eq_some_iff.mp he
    cases hc
    exact ⟨.line h, Nat.le_refl 1⟩
  | seq a b iha ihb =>
    simp only [once, bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨ea,ra,ma⟩,ha,⟨eb,rb,mb⟩,hb,hc⟩ := he
    cases hc
    obtain ⟨hA, cA⟩ := iha _ _ ha
    obtain ⟨hB, cB⟩ := ihb _ _ hb
    exact ⟨.seq hA hB, by simpa [length] using Nat.add_le_add cA cB⟩
  | ifEq l q yes no ihy ihn =>
    by_cases ht : rs l = rs q
    · simp only [once, ht, ite_true, if_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihy _ _ h
      exact ⟨.ifEqYes ht hE, by simp only [List.length_cons,length]; omega⟩
    · simp only [once, ht, ite_false, if_false, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihn _ _ h
      exact ⟨.ifEqNo ht hE, by simp only [List.length_cons,length]; omega⟩
  | ifLt l q yes no ihy ihn =>
    by_cases ht : rs l < rs q
    · simp only [once, ht, ite_true, if_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihy _ _ h
      exact ⟨.ifLtYes ht hE, by simp only [List.length_cons,length]; omega⟩
    · simp only [once, ht, ite_false, if_false, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihn _ _ h
      exact ⟨.ifLtNo ht hE, by simp only [List.length_cons,length]; omega⟩
  | branch yes no ihy ihn =>
    cases bit
    · simp only [once, Bool.false_eq_true, ite_false, if_false, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihn _ _ h
      exact ⟨.branchNo hE, by simp only [List.length_cons,length]; omega⟩
    · simp only [once, ite_true, if_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihy _ _ h
      exact ⟨.branchYes hE, by simp only [List.length_cons,length]; omega⟩
  | whileLt => simp [once] at he

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prescribed headers for the auxiliary RAM

The pair's cut lengths occupy words 0, 1 and 2. After them come the two
fixed-width group index fields, the advice field, and two equal-capacity
exterior fields. Each bit occupies one word. The nominated histogram
follows these fields, and all unused header positions are zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {w : ℕ}

/-- Represent a Boolean header or shared bit by a zero or one RAM word. -/
def encodeBit (w : ℕ) (b : Bool) : Word w := if b then 1 else 0

@[simp] theorem encodeBit_eq_one (hw : 0 < w) (b : Bool) :
    encodeBit w b = 1 ↔ b = true := by
  cases b
  · have h : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
    simp [encodeBit, Fin.ext_iff, Nat.mod_eq_of_lt h]
  · simp [encodeBit]

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_EndpointProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing signed wire endpoints and their address fields -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication IntegerMultiplication.Code FormulaRanks

def left (x : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) : Bool := decide ((x.headD []).length = 1)
def tail (x : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key := List.casesOn x [] fun _ xs => xs

/-- A source is either its own slot or the slot of its literal. A target
is the next slot in its variable cycle or the containing clause. -/
def owner (q : Body × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key :=
  let w := tail q.2
  let payload := tail w
  bif left q.2 then
    [()] :: (bif left w then payload else asSlot payload)
  else bif left w then [()] :: advance (payload,q.1) else [(),()] :: tail payload

/-- Binary fields are little endian and padded to the declared width. -/
def field (p : Tally × Tally) : List Bool :=
  Bits.resize (p.1,Carry.born p.2.length)

def swapEnd (e : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key := (bif left e then [(),()] else [()]) :: tail e

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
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

abbrev Context := Tally × Body × Body × Body

def atOwner (q : (Body × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) := sameKey 7 (owner (q.1.1,q.2),q.1.2)

/-- Site and local port ordinals are written into separate binary fields. -/
def address (q : Context × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) : List Bool :=
  let v := owner (q.1.2.1,q.2)
  let localEnds := selectWith atOwner ((q.1.2.1,v),q.1.2.2.2)
  field (q.1.1,countKeys 7 (v,q.1.2.2.1)) ++ field (tally 2,countKeys 8 (q.2,localEnds))

def context (q : Tally × Input) : Context := (q.1,slotKeys q.2,sites q.2,ends q.2)

variable {n k : ℕ} (F : SAT.CNF (Fin n)) (wd : SAT.WidthAtMost 3 F)

/-- Compute the full list of active permutation pairs. -/
def rows (q : Tally × Input) : RawTable :=
  let c := context q
  c.2.2.2.map fun e => (address (c,e),address (c,swapEnd e))

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.VPVNP_RAMWordBits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading one RAM word from a bit stream

The private choices for a reported RAM call contain fixed-width read answers.
They use the same least-significant-bit-first encoding as the shared messages.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ}

def pushLow (b : Bool) (hi : Word w) : Word (w + 1) :=
  ⟨(finTwoEquiv.symm b).val + 2 * hi.val, by
    have hb := (finTwoEquiv.symm b).isLt
    have hh := hi.isLt
    rw [pow_succ]
    omega⟩

theorem decode_digits (d : Fin w → Bool) :
    ((RAMSerialization.wordBits w).symm d).val = ∑ i, (finTwoEquiv.symm (d i)).val * 2 ^ i.val :=
  finFunctionFinEquiv_apply _

theorem decode_cons (b : Bool) (d : Fin w → Bool) :
    (RAMSerialization.wordBits (w + 1)).symm (Fin.cons b d) =
      pushLow b ((RAMSerialization.wordBits w).symm d) := by
  apply Fin.ext
  rw [decode_digits, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ, pow_succ,
    ← Nat.mul_assoc, ← Finset.sum_mul]
  simp [pushLow, decode_digits, Nat.mul_comm]

theorem wordBits_pushLow (b : Bool) (hi : Word w) :
    wordBits (pushLow b hi) = b :: wordBits hi := by
  have he := decode_cons b (RAMSerialization.wordBits w hi)
  rw [Equiv.symm_apply_apply] at he
  simp [wordBits, ← he, List.ofFn_succ]

/-- Consume one bit per iteration. Each return computes the word by a single
left shift and the addition of its low bit, without inspecting the suffix. -/
def takeWord : (w : ℕ) → List Bool → Option (Word w × List Bool)
  | 0, xs => some (0, xs)
  | _ + 1, [] => none
  | k + 1, b :: xs => (takeWord k xs).map (fun (a, tail) => (pushLow b a, tail))

theorem takeWord_sound (xs : List Bool) (a : Word w) (tail : List Bool)
    (h : takeWord w xs = some (a, tail)) : xs = wordBits a ++ tail := by
  induction w generalizing xs with
  | zero =>
    have he : ((0 : Word 0), xs) = (a, tail) := Option.some.inj h
    obtain ⟨_, rfl⟩ := Prod.mk.inj he
    simp [wordBits]
  | succ w ih =>
    cases xs with
    | nil => simp [takeWord] at h
    | cons b xs =>
      simp only [takeWord, Option.map_eq_some_iff] at h
      obtain ⟨⟨hi, ts⟩, hh, he⟩ := h
      cases he
      rw [wordBits_pushLow, List.cons_append, ih _ _ hh]

theorem takeWord_wordBits (a : Word w) (tail : List Bool) :
    takeWord w (wordBits a ++ tail) = some (a, tail) := by
  induction w with
  | zero =>
    have ha : a = 0 := by
      apply Fin.ext
      have h := a.isLt
      simp at h
      omega
    simp [wordBits, takeWord, ha]
  | succ w ih =>
    let d := RAMSerialization.wordBits (w + 1) a
    have he := decode_cons (d 0) (Fin.tail d)
    rw [Fin.cons_self_tail, Equiv.symm_apply_apply] at he
    rw [he, wordBits_pushLow, List.cons_append, takeWord, ih]
    rfl

theorem takeWord_eq_some_iff (xs : List Bool) (a : Word w) (tail : List Bool) :
    takeWord w xs = some (a, tail) ↔ xs = wordBits a ++ tail :=
  ⟨takeWord_sound xs a tail, fun he => he ▸ takeWord_wordBits a tail⟩

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_StackInterpreter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

theorem pack_poly [Fintype K] [Codec X] (f : K → X → List Bool) (hf : ∀ k, Poly (f k)) :
    Poly (fun x => pack (fun k => f k x)) := by
  have build (n : ℕ) (g : Fin n → X → List Bool) (hg : ∀ i, Poly (g i)) :
      Poly (fun x => List.ofFn (fun i => g i x)) := by
    induction n with
    | zero => simpa using (IntegerMultiplication.Code.Poly.const (X:=X) ([] : Bank))
    | succ n ih =>
      simp only [List.ofFn_succ]
      exact ((hg 0).pair (ih (fun i => g i.succ) (fun i => hg i.succ))).compose Easy.cons.poly
  exact build _ (fun i => f ((ordinal K).symm i)) (fun i => hf _)

def get [Fintype K] (k : K) (s : Bank) : List Bool := Iter.pick [] (s,tally (ordinal K k).val)

theorem get_easy [Fintype K] (k : K) : Easy (get k) :=
  (Easy.identity.pair (Easy.const _)).compose (Iter.facile [])

variable [Fintype Q] [Fintype K]

def op (i : StackOp K Q) (p : Snapshot Q) : Snapshot Q :=
  match i with
  | .push k b q => (⟨q⟩,modify k (b :: ·) p.2)
  | .pop k f => (⟨f (get k p.2).head?⟩,modify k popBits p.2)
  | .goto q => (⟨q⟩,p.2)
  | .halt _ | .choose .. => p

def step (code : StackCode K Q) (p : Snapshot Q) := op (code p.1.val) p

def run (code : StackCode K Q) := ride (step code)

end
end OAI.Computability.MultitapeWeakETH.StackInterpreter
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BitInterpreter
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calling bounded disjoint-sparsification routines on tree-encoded stacks -/

namespace OAI.Computability.MultitapeWeakETH.BitInterpreter

open IntegerMultiplication.Code StackInterpreter Algorithms.SubexponentialSAT BitProgram
open _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter (ordinal)
open _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter (popBits)
open scoped Classical
noncomputable section

variable {r s l : ℕ}

abbrev Image (r l : ℕ) := Snapshot (Control r l)

def image (c : Cfg r s l) : Image r l := (⟨c.pc,c.regs⟩,pack c.stacks)

/-- The finite register logic looks only at the indicated stack top. -/
def next (i : Instr r s l) (bits : Fin r → Bool) (top : Option Bool) : Label (Control r l) :=
  let c := execInstr i ⟨none,bits,fun _ => top.toList⟩
  ⟨c.pc,c.regs⟩

def dispatch (i : Instr r s l) (bits : Fin r → Bool) (b : Bank) : Image r l :=
  match i with
  | .push k src _ => (next i bits none,modify k (bits src :: ·) b)
  | .peek k .. => (next i bits (get k b).head?,b)
  | .pop k .. => (next i bits (get k b).head?,modify k popBits b)
  | _ => (next i bits none,b)

def act (P : Program r s l) (x : Image r l) : Image r l :=
  x.1.val.1.elim x (fun j => dispatch (P.code j) x.1.val.2 x.2)

def run (P : Program r s l) := ride (act P)

def stateImage (a : StructuredProgram.State r s) : StateImage r := (⟨a.regs⟩,pack a.stacks)

/-- Compilation is done once for the fixed subroutine. Its caller can reuse a
polynomial clock which bounds every legal invocation. -/
def call (c : StructuredCalls.Cmd r s) (port : Fin s) (q : Tally × StateImage r) : StateImage r :=
  let P := StructuredCalls.compiled c port port
  let result := run P (q.1,(⟨some P.entry,q.2.1.val⟩,q.2.2))
  (⟨result.1.val.2⟩,result.2)

end
end OAI.Computability.MultitapeWeakETH.BitInterpreter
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

def portClock (r k : ℕ) (bank : Bank) :=
  ISA.prepareBound (get (ISA.Port.persistent (r:=r) (k:=k)) bank).length
    (get (ISA.Port.logPort (r:=r) (k:=k) .occupied) bank).length + 2

attribute [local irreducible] run ISA.code ISA.entry ISA.resume? portClock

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

/-- Source addresses supply the free bits. All unused positions, including
destination addresses, have a prescribed initial zero. -/
def Padded {A : Type} (source : Wire F ↪ A) (x : A → Bool) :=
  ∀ i, i ∉ Set.range source → x i = false

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefresh
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Energy of the degree-restoring step

Section 7.3 of *VP and VNP differ over every field* concatenates all the old
wires over one base arc and replaces the segment ties in each block of ports
by a term of a fixed expander motif. There are two internal ties per ordered
pair of distinct ports. The external widths cost at most `d₀ L`; across all
blocks the internal demands cost at most `2 L`. The comparison constant
`2 γ d₀ / dH` for the metric motif is independent of the order of the block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.DegreeRefresh

open SpectralGeometry

variable {B : Type*} [Fintype B] {D dH : ℕ}

/-- In either direction the first port carries the old half-wire; the second
is the designated slot at which its segment of the external wire is read. -/
def tieWidth (target : Equiv.Perm (B × Fin D)) (lane : B × Fin D → Equiv.Perm (Fin D))
    (w : Widths B D) (z : B) (t : Tie D) : ℕ :=
  if t.1 then w (z,t.2.val.2) t.2.val.1 else incoming target lane w (z,t.2.val.2) t.2.val.1

/-- The energy of the two sets of nonlocal segment ties in a block. -/
noncomputable def demandEnergy (p : ℝ) (target : Equiv.Perm (B × Fin D))
    (lane : B × Fin D → Equiv.Perm (Fin D)) (w : Widths B D) (z : B) : ℝ :=
  ∑ t : Tie D, (tieWidth target lane w z t : ℝ) ^ 2 / p

/-- All internal ties together cost at most the old energy counted twice. Ties
at the same port are local and may be omitted even if their widths are positive. -/
theorem demandEnergy_sum_le (target : Equiv.Perm (B × Fin D))
    (lane : B × Fin D → Equiv.Perm (Fin D)) (w : Widths B D) {p : ℝ} (hp : 0 ≤ p) :
    (∑ z, demandEnergy p target lane w z) ≤ 2 * oldEnergy p w := by
  let total (z : B) (b : Widths B D) := ∑ j, ∑ i, (b (z,j) i : ℝ) ^ 2 / p
  have hlocal (z : B) : demandEnergy p target lane w z ≤
      total z w + total z (incoming target lane w) := by
    have haux (b : Widths B D) : (∑ u : {q : Fin D × Fin D // q.1 ≠ q.2},
        (b (z,u.val.2) u.val.1 : ℝ) ^ 2 / p) ≤ total z b := by
      refine (offDiagonal_le (fun q ↦ (b (z,q.2) q.1 : ℝ) ^ 2 / p)
        (fun _ ↦ div_nonneg (sq_nonneg _) hp)).trans_eq ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa [demandEnergy, Fintype.sum_prod_type, Fintype.sum_bool, tieWidth] using
      add_le_add (haux w) (haux (incoming target lane w))
  have h := Finset.sum_le_sum (s := Finset.univ) fun z _ ↦ hlocal z
  have htotal (b : Widths B D) : ∑ z, total z b = oldEnergy p b := by
    rw [oldEnergy, Fintype.sum_prod_type]
  rw [Finset.sum_add_distrib, htotal, htotal, oldEnergy_incoming, ← two_mul] at h
  exact h

/-- Summing the termwise energy inequality of Theorem 6.1 over all blocks
gives Equation (7.3). The additive term is exactly `C · P²` when the motif's
scaled additive constant is `C` and `P = #blocks · D`. -/
theorem refresh_energy_le (target : Equiv.Perm (B × Fin D))
    (lane : B × Fin D → Equiv.Perm (Fin D)) (w : Widths B D) (supply : B → ℝ)
    {p p' d₀ H' C : ℝ} (hp : 0 < p) (hp' : 0 < p') (hH : 0 ≤ H')
    (hmass : (D : ℝ) * p = d₀ * p') (hold : 1 / p = (Fintype.card B : ℝ) * D * D)
    (hterm : ∀ z, supply z ≤ H' * demandEnergy p target lane w z + C / p) :
    externalEnergy p' w + ∑ z, supply z ≤
      (d₀ + 2 * H') * oldEnergy p w + C * ((Fintype.card B : ℝ) * D) ^ 2 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun z _ ↦ hterm z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs
  have hinc := mul_le_mul_of_nonneg_left (demandEnergy_sum_le target lane w hp.le) hH
  have hconst : (Fintype.card B : ℝ) * (C / p) = C * ((Fintype.card B : ℝ) * D) ^ 2 := by
    rw [show C / p = C * (1 / p) by ring, hold]
    ring
  rw [hconst] at hs
  linarith only [externalEnergy_le w hp hp' hmass, hs, hinc]

end Compression.DegreeRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

/-- Widths of the external, internal and padding slots, respectively. -/
def newWidths (hd : dH + 1 ≤ d₀) (w : Widths B D) (s : B → Fin D × Fin dH → ℕ)
    (u : B × Fin D) (k : Fin d₀) : ℕ :=
  match (refreshSlots hd).symm k with
  | .inl _ => ∑ j, w u j
  | .inr (.inl h) => s u.1 (u.2,h)
  | .inr (.inr _) => 0

theorem newWidths_energy (hd : dH + 1 ≤ d₀) (w : Widths B D) (s : B → Fin D × Fin dH → ℕ)
    (p' : ℝ) :
    (∑ u, ∑ k, (newWidths hd w s u k : ℝ) ^ 2 / p') =
      externalEnergy p' w + ∑ z, internalEnergy p' (s z) := by
  have localEnergy (u : B × Fin D) :
      (∑ k, (newWidths hd w s u k : ℝ) ^ 2 / p') =
        ((∑ j, w u j : ℕ) : ℝ) ^ 2 / p' + ∑ h, (s u.1 (u.2,h) : ℝ) ^ 2 / p' := by
    rw [← (refreshSlots hd).sum_comp (fun k ↦ (newWidths hd w s u k : ℝ) ^ 2 / p')]
    simp [Fintype.sum_sum_type, newWidths]
  simp only [localEnergy, Finset.sum_add_distrib, internalEnergy, externalEnergy, Fintype.sum_prod_type]

omit [Fintype B] in
/-- The internal motif inequality uses demand mass one and supply mass
`D / d₀`. Multiplying by the reciprocal old arc mass restores the actual
energies used in the network. -/
theorem internalEnergy_of_motif (target : Equiv.Perm (B × Fin D))
    (lane : B × Fin D → Equiv.Perm (Fin D)) (w : Widths B D) (s : Fin D × Fin dH → ℕ) (z : B)
    {H' C p p' : ℝ} (hp : 0 < p) (hd₀ : 0 < d₀)
    (hmass : (D : ℝ) * p = d₀ * p')
    (hterm : (∑ e, (s e : ℝ) ^ 2 / ((D : ℝ) / d₀)) ≤
      H' * (∑ t : Tie D, (tieWidth target lane w z t : ℝ) ^ 2) + C) :
    internalEnergy p' s ≤ H' * demandEnergy p target lane w z + C / p := by
  have hd₀' : 0 < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀
  have heq : (D : ℝ) / d₀ * p = p' := by
    rw [div_mul_eq_mul_div, div_eq_iff hd₀'.ne', mul_comm p']
    exact hmass
  have h := div_le_div_of_nonneg_right hterm hp.le
  simp only [div_eq_mul_inv, Finset.sum_mul, add_mul, mul_assoc] at h
  simp only [internalEnergy, demandEnergy, div_eq_mul_inv, Finset.mul_sum]
  have hscale : (↑D * (↑d₀ : ℝ)⁻¹)⁻¹ * p⁻¹ = p'⁻¹ := by
    rw [← mul_inv, ← heq, div_eq_mul_inv]
  simpa only [hscale, Finset.mul_sum, mul_assoc] using h

/-- The network estimate (7.3) for the actual refreshed widths, including
the zero-width padding slots. `B` indexes blocks of `D` ports. The leading
coefficient is independent of `D` whenever the chosen motif coefficient is. -/
theorem newWidths_energy_le [Nonempty B] (hd : dH + 1 ≤ d₀) (hD : 0 < D)
    (target : Equiv.Perm (B × Fin D)) (lane : B × Fin D → Equiv.Perm (Fin D))
    (w : Widths B D) (s : B → Fin D × Fin dH → ℕ) {H' C : ℝ} (hH : 0 ≤ H')
    (hterm : ∀ z, (∑ e, (s z e : ℝ) ^ 2 / ((D : ℝ) / d₀)) ≤
      H' * (∑ t : Tie D, (tieWidth target lane w z t : ℝ) ^ 2) + C) :
    let P := (Fintype.card B : ℝ) * D
    (∑ u, ∑ k, (newWidths hd w s u k : ℝ) ^ 2 / (1 / (P * d₀))) ≤
      (d₀ + 2 * H') * oldEnergy (1 / (P * D)) w + C * P ^ 2 := by
  let P := (Fintype.card B : ℝ) * D
  let p := 1 / (P * D)
  let p' := 1 / (P * d₀)
  have hd₀ : 0 < d₀ := by omega
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hd₀' : 0 < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀
  have hB : 0 < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hP : 0 < P := mul_pos hB hD'
  have hp : 0 < p := by dsimp [p] <;> positivity
  have hp' : 0 < p' := by dsimp [p'] <;> positivity
  have hm : (D : ℝ) * p = d₀ * p' := by dsimp [p,p']; field_simp
  have ho : 1 / p = (Fintype.card B : ℝ) * D * D := by simp [p,P]
  dsimp only
  rw [newWidths_energy]
  exact refresh_energy_le target lane w (fun z ↦ internalEnergy p' (s z)) hp hp' hH hm ho
    (fun z ↦ internalEnergy_of_motif target lane w _ z hp hd₀ hm (hterm z))

section ActualSlots

variable {V H L : Type*}

/-- Present the actual old width profile in the source order of each bundle. -/
def bundleWidths (port : H ≃ Fin D) (w : (V × Fin D) × (H × L) → ℕ) : Widths (V × L) D :=
  fun b j ↦ w ((bundleCoordinates port).symm (b,j))

/-- The profile assigned to the actual slots of the new lifted topology. -/
def actualWidths (hd : dH + 1 ≤ d₀) (port : H ≃ Fin D) (w : (V × Fin D) × (H × L) → ℕ)
    (s : (V × L) → Fin D × Fin dH → ℕ) (a : ((V × Fin D) × Fin d₀) × L) : ℕ :=
  newWidths hd (bundleWidths port w) s (refreshedCoordinates a).1 (refreshedCoordinates a).2

variable [Fintype V] [Fintype H] [Fintype L]

theorem bundleWidths_energy (port : H ≃ Fin D) (w : (V × Fin D) × (H × L) → ℕ) (p : ℝ) :
    oldEnergy p (bundleWidths port w) = ∑ a, (w a : ℝ) ^ 2 / p := by
  unfold oldEnergy
  rw [← Fintype.sum_prod_type']
  exact (bundleCoordinates port).symm.sum_comp (fun a ↦ (w a : ℝ) ^ 2 / p)

/-- Equation (7.3) in the original and refreshed actual-arc coordinates. The
two half-wire ties use the old graph's residual-lane shift and its port shift,
so all widths may vary with the lane. -/
theorem actualWidths_energy_le [Nonempty V] [Nonempty L] [AddCommGroup H] [AddCommGroup L]
    (G : LiftedSlots V D (H × L)) (port : H ≃ Fin D) (hd : dH + 1 ≤ d₀) (hD : 0 < D)
    (w : (V × Fin D) × (H × L) → ℕ) (s : (V × L) → Fin D × Fin dH → ℕ)
    {H' C : ℝ} (hH : 0 ≤ H')
    (hterm : ∀ z, (∑ e, (s z e : ℝ) ^ 2 / ((D : ℝ) / d₀)) ≤
      H' * (∑ t : Tie D, (tieWidth (bundleTarget G) (bundlePort G port) (bundleWidths port w) z t : ℝ) ^ 2) + C) :
    let P := (Fintype.card (V × (H × L)) : ℝ)
    (∑ a, (actualWidths hd port w s a : ℝ) ^ 2 / (1 / (P * d₀))) ≤
      (d₀ + 2 * H') * (∑ a, (w a : ℝ) ^ 2 / (1 / (P * D))) + C * P ^ 2 := by
  have hcard : Fintype.card (V × (H × L)) = Fintype.card (V × L) * D := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_congr port, Fintype.card_fin, Fintype.card_prod]
    ring
  dsimp only
  rw [hcard, Nat.cast_mul]
  have hh := newWidths_energy_le hd hD (bundleTarget G) (bundlePort G port) (bundleWidths port w) s hH hterm
  dsimp only at hh
  rw [bundleWidths_energy] at hh
  apply le_trans (le_of_eq ?_) hh
  rw [← Fintype.sum_prod_type']
  exact refreshedCoordinates.sum_comp (fun u ↦
    (newWidths hd (bundleWidths port w) s u.1 u.2 : ℝ) ^ 2 /
      (1 / ((Fintype.card (V × L) : ℝ) * D * d₀)))

end ActualSlots

end Compression.DegreeRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshPayloads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared payloads of the refreshed graph

The summation over the actual arcs in (7.1) is equivalent to choosing the
external strings and a separate internal expander assignment in each block.
Every padding arc carries the unique string of length zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

variable {V L : Type*} {D dH d₀ : ℕ}

/-- Read the block, its port, and the class of the numbered slot. -/
def arcCoordinates (hd : dH + 1 ≤ d₀) :
    ActualArc V L D d₀ ≃ ((V × L) × Fin D) × RefreshSlot dH d₀ where
  toFun a := (((a.1.1.1,a.1.2),a.1.1.2), (refreshSlots hd).symm a.2)
  invFun q := (((q.1.1.1,q.1.2),q.1.1.2), refreshSlots hd q.2)
  left_inv _ := by simp
  right_inv _ := by simp

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshKernel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact external-wire contraction in the degree refresh

Section 7.3 of *VP and VNP differ over every field* consumes one port index
per lane and concatenates all port payloads on each old base arc in source
port order. At each block, outgoing and incoming half-wires are tied to their
segments of the appropriate external wires. Summing the external payloads
restores the old network coefficient for every assignment of its half-wires.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

variable {B H L V : Type*} {d : ℕ}

/-- Each old slot endpoint belongs to its block at the indicated port. -/
def source (a : Arc B d) : B × Fin d := (a.1.1,a.2)

/-- External strings are concatenated in order of the old source ports. -/
abbrev External (w : Arc B d → ℕ) := (s : B × Fin d) → Word (∑ j : Fin d, w (s,j))

/-- Extract one old payload from the concatenated external string. -/
def segment (w : Arc B d → ℕ) (z : External w) (a : Arc B d) : Word (w a) :=
  fun i ↦ z a.1 (finSigmaFinEquiv (n := fun j ↦ w (a.1,j)) ⟨a.2,i⟩)

/-- Ordered concatenation and segment extraction are mutually inverse, including
for bundles containing zero-width fields. -/
def segmentsEquiv (w : Arc B d → ℕ) : External w ≃ ((a : Arc B d) → Word (w a)) where
  toFun := segment w
  invFun x s i :=
    let p := (finSigmaFinEquiv (n := fun j ↦ w (s,j))).symm i
    x (s,p.1) p.2
  left_inv z := by
    funext s i
    simp [segment]
  right_inv x := by
    funext a i
    rcases a with ⟨s,j⟩
    exact congrArg (fun p : (k : Fin d) × Fin (w (s,k)) ↦ x (s,p.1) p.2)
      ((finSigmaFinEquiv (n := fun k ↦ w (s,k))).symm_apply_apply ⟨j,i⟩)

variable (R : Type*) [CommSemiring R]

variable [Fintype B]

/-- The unexpanded wire tensor on the individual old ports. -/
noncomputable def oldNetwork (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ) :=
  VPVNP.WireTensor.wireNetwork (k := R) source (fun a ↦ source (t a)) (fun a ↦ Word (w a))

variable {R}

/-- The source half-wire is tied to the matching segment at the outgoing slot's port. -/
noncomputable def outgoingTest (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ)
    (x : (v : B × Fin d) → (oldNetwork R t w).Basis v) (z : External w) (a : Arc B d) : R :=
  segmentTest R ((x (source a)).1 a rfl) (segment w z a)

/-- At an incoming slot, the external segment uses the order of its original source.
Inverting the old slot permutation recovers both its source port and its width. -/
noncomputable def incomingTest (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ)
    (x : (v : B × Fin d) → (oldNetwork R t w).Basis v) (z : External w) (q : Arc B d) : R :=
  let a := t.symm q
  segmentTest R (segment w z a) ((x (source (t a))).2 a rfl)

/-- All segment ties in a block. For a slot equal to the old port its tie is local. -/
noncomputable def blockTies (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ)
    (x : (v : B × Fin d) → (oldNetwork R t w).Basis v) (z : External w) (s : B) : R :=
  ∏ i : Fin d, ∏ j : Fin d, outgoingTest t w x z ((s,i),j) * incomingTest t w x z ((s,i),j)

theorem prod_blockTies (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ)
    (x : (v : B × Fin d) → (oldNetwork R t w).Basis v) (z : External w) :
    ∏ s, blockTies t w x z s =
      (∏ a : Arc B d, outgoingTest t w x z a) * (∏ a : Arc B d, incomingTest t w x z (t a)) := by
  rw [Equiv.prod_comp t (incomingTest t w x z), ← Finset.prod_mul_distrib]
  simp only [Fintype.prod_prod_type, blockTies]

/-- Before the internal demand networks are converted, summing the external
bundle assignments gives the old wire equality tensor entrywise. -/
theorem external_contraction (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ)
    (x : (v : B × Fin d) → (oldNetwork R t w).Basis v) :
    (oldNetwork R t w).coeff x = ∑ z : External w, ∏ s, blockTies t w x z s := by
  classical
  let u (a : Arc B d) := (x (source a)).1 a rfl
  let v (a : Arc B d) := (x (source (t a))).2 a rfl
  let F (y : (a : Arc B d) → Word (w a)) :=
    (∏ a, segmentTest R (u a) (y a)) * (∏ a, segmentTest R (y a) (v a))
  have hprod (z : External w) : (∏ s, blockTies t w x z s) = F (segmentsEquiv w z) := by
    rw [prod_blockTies]
    change _ * _ = (∏ a, outgoingTest t w x z a) * ∏ a, segmentTest R (segment w z a) (v a)
    congr 1
    exact Finset.prod_congr rfl fun a _ ↦
      congrArg (fun q ↦ segmentTest R (segment w z q) (v q)) (t.symm_apply_apply a)
  simp_rw [hprod]
  rw [(segmentsEquiv w).sum_comp F]
  have htest (a b : (e : Arc B d) → Word (w e)) :
      (∏ e, segmentTest R (a e) (b e)) = segmentTest R a b := by
    by_cases hab : a = b
    · subst b; simp [segmentTest]
    · obtain ⟨e, he⟩ := Function.ne_iff.mp hab
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [segmentTest, he])]
      simp [segmentTest, hab]
  have hentry : (oldNetwork R t w).coeff x = ∏ a, segmentTest R (u a) (v a) := by
    apply Finset.prod_congr rfl
    intro a _
    simp [segmentTest, u, v]
  rw [hentry, htest]
  simp only [F, htest]
  simp [segmentTest]

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshMotif
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The internal demand tensor of a degree refresh

In Section 7.3 of *VP and VNP differ over every field*, the nonlocal segment
ties in one block form two copies of the directed complete graph on the
ports, with its loops removed. The omitted ties are diagonal checks performed
locally. The remaining ties are evaluated on the binary wire basis used in
Theorem 6.1. An ordinary sum identity for this motif thus substitutes directly
into the external-wire contraction.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

open WireTensor DegreeRefresh

variable {B R : Type*} {d : ℕ}

/-- The old arc supplying this segment is recovered by inverting the port
permutation when the tie belongs to an incoming slot. -/
def internalWidth (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ) (s : B) (e : Tie d) : ℕ :=
  if e.1 then w ((s,tieTarget e),tieSource e) else w (t.symm ((s,tieTarget e),tieSource e))

/-- The equality tensor of the two off-diagonal copies, in the basis
`Fin (2 ^ width)` of the fixed-motif theorem. -/
noncomputable def internalDemand (R : Type*) [CommSemiring R] (t : Equiv.Perm (Arc B d))
    (w : Arc B d → ℕ) (s : B) :=
  wireNetwork (k := R) tieSource tieTarget (fun e ↦ Fin (2 ^ internalWidth t w s e))

/-- Segment lists for the two external half-wires incident to a port, in
source-port order for the outgoing list and destination-port order for the incoming one. -/
abbrev PortSegments (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ) (s : B) (i : Fin d) :=
  ((j : Fin d) → Word (w ((s,i),j))) × ((j : Fin d) → Word (w (t.symm ((s,i),j))))

/-- Read the two incident external wires in the prescribed segment order. -/
def portSegments (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ) (z : External w)
    (s : B) (i : Fin d) : PortSegments t w s i :=
  (fun j ↦ segment w z ((s,i),j), fun j ↦ segment w z (t.symm ((s,i),j)))

/-- Encode a port's Boolean payload as the binary index of its motif wire. -/
def wordIndex (n : ℕ) : Word n ≃ Fin (2 ^ n) :=
  ((Equiv.refl _).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

variable [CommSemiring R] [Fintype B]

/-- Read an incoming half-wire directly from its destination port. -/
def incomingHalf (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ) (s : B) (i j : Fin d)
    (x : (oldNetwork R t w).Basis (s,i)) : Word (w (t.symm ((s,j),i))) :=
  x.2 (t.symm ((s,j),i)) (congrArg source (t.apply_symm_apply ((s,j),i))).symm

/-- The argument of a motif map at a single port. Its first coordinates read
the old incident wires, and its second coordinates read external segments. -/
noncomputable def portInput (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ) (s : B) (i : Fin d)
    (x : (oldNetwork R t w).Basis (s,i)) (z : PortSegments t w s i) :
    (internalDemand R t w s).Basis i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b,⟨⟨p,j⟩,hpj⟩⟩ h
    change i = p at h
    subst p
    cases b
    · exact wordIndex _ (incomingHalf t w s i j x)
    · exact wordIndex _ (x.1 ((s,j),i) rfl)
  · rintro ⟨b,⟨⟨p,j⟩,hpj⟩⟩ h
    change i = j at h
    subst j
    cases b
    · exact wordIndex _ (z.2 p)
    · exact wordIndex _ (z.1 p)

/-- Both diagonal ties are tested inside their common port. -/
noncomputable def portDiagonal (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ) (s : B)
    (i : Fin d) (x : (oldNetwork R t w).Basis (s,i)) (z : PortSegments t w s i) : R :=
  segmentTest R (x.1 ((s,i),i) rfl) (z.1 i) *
    segmentTest R (z.2 i) (incomingHalf t w s i i x)

theorem incomingTest_at (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ)
    (x : (v : B × Fin d) → (oldNetwork R t w).Basis v) (z : External w)
    (s : B) (p j : Fin d) :
    incomingTest t w x z ((s,j),p) =
      segmentTest R ((portSegments t w z s j).2 p) (incomingHalf t w s p j (x (s,p))) := by
  have hx (a : Arc B d) (v : B × Fin d) (hv : v = source (t a)) :
      (x (source (t a))).2 a rfl = (x v).2 a hv := by subst v; rfl
  exact congrArg (segmentTest R (segment w z (t.symm ((s,j),p))))
    (hx _ _ (congrArg source (t.apply_symm_apply ((s,j),p))).symm)

theorem testIndex {n : ℕ} (u v : Word n) :
    segmentTest R u v = segmentTest R (wordIndex n u) (wordIndex n v) := by
  simp [segmentTest]

theorem testIndexRev {n : ℕ} (u v : Word n) :
    segmentTest R v u = segmentTest R (wordIndex n u) (wordIndex n v) := by
  simp [segmentTest, eq_comm]

/-- Entrywise decomposition into all local checks and the nonlocal binary
demand tensor, with each old half-wire and external segment read at its port. -/
theorem blockTies_factor (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ)
    (x : (v : B × Fin d) → (oldNetwork R t w).Basis v) (z : External w) (s : B) :
    blockTies t w x z s =
      (∏ i, portDiagonal t w s i (x (s,i)) (portSegments t w z s i)) *
      (internalDemand R t w s).coeff
        (fun i ↦ portInput t w s i (x (s,i)) (portSegments t w z s i)) := by
  let out (p j : Fin d) := outgoingTest t w x z ((s,j),p)
  let inc (p j : Fin d) := incomingTest t w x z ((s,j),p)
  change (∏ j, ∏ p, out p j * inc p j) = _
  rw [splitPortProduct (fun p j ↦ out p j * inc p j)]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ congrArg (_ * ·) (incomingTest_at t w x z s i i)
  · change _ = ∏ e : Tie d, _
    rw [Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    rintro ⟨⟨p,j⟩,hne⟩ _
    dsimp only [out, inc, portInput, tieSource, tieTarget, portSegments, internalDemand]
    rw [incomingTest_at]
    exact congrArg₂ (· * ·)
      (testIndex (R := R) ((x (s,p)).1 ((s,j),p) rfl) (segment w z ((s,j),p)))
      (testIndexRev (R := R) (incomingHalf t w s p j (x (s,p))) (segment w z (t.symm ((s,j),p))))

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the incident external wires of a bundle matching

When an arc matching sends whole bundles to whole bundles, the incoming
segments at a port all come from one external wire. Their offsets are still
determined by their order within the original source bundle.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Refresh

variable {B : Type*} {d : ℕ}

def readBundleSegment (w : Arc B d → ℕ) (a : Arc B d) {b : B × Fin d}
    (hab : a.1 = b) (word : Word (∑ j, w (b,j))) : Word (w a) := by
  subst b
  exact fun k ↦ word (finSigmaFinEquiv (n := fun j ↦ w (a.1,j)) ⟨a.2,k⟩)

theorem readBundleSegment_external (w : Arc B d → ℕ) (z : External w)
    (a : Arc B d) {b : B × Fin d} (hab : a.1 = b) :
    readBundleSegment w a hab (z b) = segment w z a := by
  subst b
  rfl

/-- Read all segments at a port using just the two external half-wires there.
The inverse matching recovers each incoming segment's source-port index. -/
def incidentPortSegments (t : Equiv.Perm (Arc B d)) (target : Equiv.Perm (B × Fin d))
    (h : ∀ a : Arc B d, (t a).1 = target a.1) (w : Arc B d → ℕ) (p : B × Fin d)
    (outWord : Word (∑ j, w (p,j))) (inWord : Word (∑ j, w (target.symm p,j))) :
    PortSegments t w p.1 p.2 :=
  (fun j ↦ readBundleSegment w (p,j) rfl outWord, fun j ↦
    readBundleSegment w (t.symm (p,j)) (by
      apply target.injective
      rw [← h, t.apply_symm_apply, target.apply_symm_apply]) inWord)

/-- On a global assignment of external words the local reader agrees with
direct extraction from each arc's original bundle. -/
@[simp] theorem incidentPortSegments_external (t : Equiv.Perm (Arc B d))
    (target : Equiv.Perm (B × Fin d)) (h : ∀ a : Arc B d, (t a).1 = target a.1)
    (w : Arc B d → ℕ) (p : B × Fin d) (z : External w) :
    incidentPortSegments t target h w p (z p) (z (target.symm p)) =
      portSegments t w z p.1 p.2 := by
  apply Prod.ext
  · rfl
  · funext j
    exact readBundleSegment_external w z _ _

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshPorts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Incident external words in the degree refresh

In Section 7.3 of *VP and VNP differ over every field*, each destination slot
receives all its segments in one external word, ordered by the original source
ports. This gives a local evaluator of the two segment lists at every port and
identifies the widths used by its internal tensor with the widths in the energy
estimate.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Refresh

variable {H L V : Type*} {d : ℕ} [AddCommGroup H] [AddCommGroup L]
  (G : LiftedSlots V d (H × L)) (port : H ≃ Fin d)

/-- The destination slot determines the incoming bundle. Invert its port
translation to recover the segment's position in the source ordering. -/
theorem oldPortMatching_symm_apply (b : (V × L) × Fin d) (j : Fin d) :
    (oldPortMatching G port).symm (b,j) =
      ((bundleTarget G).symm b, (bundlePort G port ((bundleTarget G).symm b)).symm j) := by
  apply (oldPortMatching G port).injective
  simp only [oldPortMatching_apply, Equiv.apply_symm_apply]

/-- Every old port in the same external word reaches the same block and slot. -/
theorem oldPortMatching_bundle (a : Arc (V × L) d) :
    (oldPortMatching G port a).1 = bundleTarget G a.1 := rfl

variable {dH d₀ : ℕ} (P : SlotGraph (Fin d) dH) (hD : 1 < d) (hd : dH + 1 ≤ d₀)

/-- For the actual matching, every internal tensor factor has the bit width
charged to the corresponding tie by the energy inequality. -/
theorem internalWidth_eq_tieWidth (w : Arc (V × L) d → ℕ) (s : V × L) (e : DegreeRefresh.Tie d) :
    internalWidth (oldPortMatching G port) w s e =
      DegreeRefresh.tieWidth (bundleTarget G) (bundlePort G port) (fun b j ↦ w (b,j)) s e := by
  simp only [internalWidth, DegreeRefresh.tieWidth, DegreeRefresh.incoming, tieTarget, tieSource,
    oldPortMatching_symm_apply]

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshExpansion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding all degree-refresh motifs

Each block independently chooses a term of its internal motif identity. For
that choice, the product of block contractions is a sum over one shared
payload per internal supply edge. The outer external wire assignment remains
common to both of its incident blocks. This gives the portwise product and
the branch-dependent sums in equation (7.1) for the degree refresh.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

open WireTensor

variable {B R S : Type*} {d : ℕ} [Fintype B] [Fintype S] [CommSemiring R]
variable {I : B → Type*} [∀ s, Fintype (I s)]
variable (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ) (a b : S → Fin d)
variable (A : (s : B) → I s → S → Type*) [∀ s i e, Fintype (A s i e)]

/-- The local supply network in the selected term of one block. -/
noncomputable abbrev blockSupply (s : B) (i : I s) :=
  wireNetwork (k := R) a b (A s i)

variable (M : ∀ s (i : I s) j, (internalDemand R t w s).Basis j →
  (blockSupply (R := R) a b A s i).Basis j → R)

/-- The matrix entry at one port multiplies its two local diagonal tests by
the entry of the block motif map. Only the incident half-wires are read. -/
noncomputable def refreshFactor (s : B) (i : I s) (j : Fin d)
    (x : (oldNetwork R t w).Basis (s,j)) (z : PortSegments t w s j)
    (y : (blockSupply (R := R) a b A s i).Basis j) : R :=
  portDiagonal t w s j x z * M s i j (portInput t w s j x z) y

/-- The external-bundle identity and the ordinary local identities in all
blocks give the edge-indexed expansion with independent choices in each block. -/
theorem refresh_edge_expansion
    (h : ∀ s, (internalDemand R t w s).coeff =
      ∑ i, applyLocal (M s i) (blockSupply (R := R) a b A s i).coeff)
    (x : (v : B × Fin d) → (oldNetwork R t w).Basis v) :
    (oldNetwork R t w).coeff x =
      ∑ c : (s : B) → I s, ∑ z : External w, ∑ y : (s : B) → (e : S) → A s (c s) e,
        ∏ s, ∏ j, refreshFactor t w a b A M s (c s) j (x (s,j)) (portSegments t w z s j)
          (edgeAssignment a b (y s) j) := by
  let term (z : External w) (s : B) (i : I s) (y : (e : S) → A s i e) :=
    ∏ j, refreshFactor t w a b A M s i j (x (s,j)) (portSegments t w z s j)
      (edgeAssignment a b y j)
  have localSum (z : External w) (s : B) :
      blockTies t w x z s = ∑ i, ∑ y, term z s i y := by
    rw [blockTies_factor, h, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [applyLocal_wireNetwork a b (A s i) (M s i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    exact (Finset.prod_mul_distrib).symm
  rw [external_contraction]
  simp_rw [localSum]
  simp_rw [Fintype.prod_sum]
  exact Finset.sum_comm

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshStep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The degree refresh as a placed wire-kernel step

In Section 7.3, each old position becomes a port of its block. Its vertex
factor stays whole at that port. The local map reads the outgoing external
word, the incoming word in source-segment order, and the selected supply
half-wires. All padding wires have their unique zero-bit payload.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

open WireTensor NetworkKernel

variable {B S : Type} {d : ℕ} [Fintype B] [Fintype S]

/-- The old wire network in block, slot, and old source-port coordinates. -/
noncomputable def oldWireGraph (t : Equiv.Perm (Arc B d)) (w : Arc B d → ℕ) : Network where
  Site := B × Fin d
  siteFintype := inferInstance
  Edge := Arc B d
  edgeFintype := inferInstance
  src := source
  dst e := source (t e)
  Payload e := Word (w e)
  payloadFintype _ := inferInstance

def outputPayload (w : Arc B d → ℕ) (A : B → S → Type) (pad : ℕ) :
    OutputEdge B S d pad → Type
  | .inl p => Word (∑ j, w (p,j))
  | .inr (.inl (s,e)) => A s e
  | .inr (.inr _) => Word 0

/-- The selected output has one external slot per port. Each copy of the
supply graph lies within one block, as do all cyclic padding arcs. -/
noncomputable def refreshOutput (target : Equiv.Perm (B × Fin d)) (w : Arc B d → ℕ)
    (a b : S → Fin d) (A : B → S → Type) [∀ s e, Fintype (A s e)] (pad : ℕ) : Network where
  Site := B × Fin d
  siteFintype := inferInstance
  Edge := OutputEdge B S d pad
  edgeFintype := inferInstance
  src
    | .inl p => p
    | .inr (.inl (s,e)) => (s,a e)
    | .inr (.inr (p,_)) => p
  dst
    | .inl p => target p
    | .inr (.inl (s,e)) => (s,b e)
    | .inr (.inr ((s,i),_)) => (s,finRotate d i)
  Payload := outputPayload w A pad
  payloadFintype
    | .inl _ => inferInstanceAs (Fintype (Word _))
    | .inr (.inl (s,e)) => inferInstanceAs (Fintype (A s e))
    | .inr (.inr _) => inferInstanceAs (Fintype (Word 0))

variable (target : Equiv.Perm (B × Fin d)) (w : Arc B d → ℕ) (a b : S → Fin d)
  (A : B → S → Type) [∀ s e, Fintype (A s e)] (pad : ℕ)

/-- Concatenated external words and internal assignments together specify
one assignment to the output wires, with every padding slot uniquely filled. -/
def outputAssignments :
    External w × ((s : B) → (e : S) → A s e) ≃
      ((e : (refreshOutput target w a b A pad).Edge) →
        (refreshOutput target w a b A pad).Payload e) where
  toFun zy
    | .inl p => zy.1 p
    | .inr (.inl (s,e)) => zy.2 s e
    | .inr (.inr _) => Fin.elim0
  invFun q := (fun p ↦ q (.inl p), fun s e ↦ q (.inr (.inl (s,e))))
  left_inv _ := rfl
  right_inv q := by
    funext e
    rcases e with p | ⟨s,e⟩ | p
    · rfl
    · rfl
    · exact Subsingleton.elim (α := Word 0) _ _

variable {R : Type*} [CommSemiring R]

/-- The two half-wire lists of the supply motif are read from the internal
arcs of this block, retaining their independent source and target values. -/
def supplyHalf (p : B × Fin d) (u : (refreshOutput target w a b A pad).Half p) :
    (wireNetwork (k := R) a b (A p.1)).Basis p.2 :=
  (fun e h ↦ u.1 (.inr (.inl (p.1,e))) (Prod.ext rfl h),
   fun e h ↦ u.2 (.inr (.inl (p.1,e))) (Prod.ext rfl h))

variable {I : B → Type} [∀ s, Fintype (I s)]

/-- The port-local term of (7.1) for one joint selection of the block motif maps. -/
noncomputable def refreshTerm (t : Equiv.Perm (Arc B d)) (target : Equiv.Perm (B × Fin d))
    (ht : ∀ e : Arc B d, (t e).1 = target e.1) (w : Arc B d → ℕ) (a b : S → Fin d)
    (A : (s : B) → I s → S → Type) [∀ s i e, Fintype (A s i e)]
    (M : ∀ s (i : I s) j, (internalDemand R t w s).Basis j →
      (blockSupply (R := R) a b A s i).Basis j → R)
    (pad : ℕ) (c : (s : B) → I s) : Term R (oldWireGraph t w) where
  output := refreshOutput target w a b (fun s ↦ A s (c s)) pad
  place := id
  kernel p x u :=
    let z := incidentPortSegments t target ht w p (u.1 (.inl p) rfl)
      (u.2 (.inl (target.symm p)) (target.apply_symm_apply p).symm)
    refreshFactor t w a b A M p.1 (c p.1) p.2 (x p rfl) z
      (supplyHalf target w a b (fun s ↦ A s (c s)) pad p u)

variable (t : Equiv.Perm (Arc B d)) (ht : ∀ e : Arc B d, (t e).1 = target e.1)
  (labels : (s : B) → I s → S → Type) [∀ s i e, Fintype (labels s i e)]
  (M : ∀ s (i : I s) j, (internalDemand R t w s).Basis j →
    (blockSupply (R := R) a b labels s i).Basis j → R)

omit [∀ s, Fintype (I s)] in
/-- For a selected term the shared output-edge sum equals the sum over the
external strings and the independent internal assignments in every block. -/
theorem refreshTerm_value (c : (s : B) → I s) (x : ∀ p, (oldWireGraph t w).Half p) :
    (refreshTerm t target ht w a b labels M pad c).value x =
      ∑ z : External w, ∑ y : (s : B) → (e : S) → labels s (c s) e,
        ∏ s, ∏ j, refreshFactor t w a b labels M s (c s) j (x (s,j))
          (portSegments t w z s j) (edgeAssignment a b (y s) j) := by
  let term := refreshTerm t target ht w a b labels M pad c
  let f (u : (e : term.output.Edge) → term.output.Payload e) :=
    ∏ p, term.kernel p (fun q _ ↦ x q) (edgeAssignment term.output.src term.output.dst u p)
  rw [Term.value_eq_edgeSum]
  change (∑ u, f u) = _
  let split := outputAssignments target w a b (fun s ↦ labels s (c s)) pad
  refine (split.sum_comp f).symm.trans ?_
  refine (Fintype.sum_prod_type (fun u ↦ f (split u))).trans ?_
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  change (∏ p : B × Fin d, _) = _
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro s _
  apply Finset.prod_congr rfl
  intro j _
  change refreshFactor t w a b labels M s (c s) j (x (s,j))
    (incidentPortSegments t target ht w (s,j) (z (s,j)) (z (target.symm (s,j))))
    (edgeAssignment a b (y s) j) = _
  rw [incidentPortSegments_external]

/-- An ordinary motif identity in each block produces the degree-refresh
step of (7.1), with identity placement in the grouped port coordinates. -/
noncomputable def refreshStep
    (h : ∀ s, (internalDemand R t w s).coeff =
      ∑ i, applyLocal (M s i) (blockSupply (R := R) a b labels s i).coeff) :
    Step R (oldWireGraph t w) where
  Choice := (s : B) → I s
  choiceFintype := inferInstance
  term := refreshTerm t target ht w a b labels M pad
  exact_eq x := by
    simp only [refreshTerm_value]
    exact refresh_edge_expansion t w a b labels M h x

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshActualStep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The degree refresh on the actual lifted slots

The blockwise contraction uses source-port order within each bundle. The
isomorphisms below restore the original and refreshed slot coordinates,
including their lane translations, without identifying parallel arcs. The
actual widths are those charged to equation (7.3).
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

open NetworkKernel

variable {V H L : Type} {D dH d₀ : ℕ}

/-- Restore the outgoing slot number and the source lane of an individual
old segment. -/
def originalEdges (port : H ≃ Fin D) : Arc (V × L) D ≃ (V × (H × L)) × Fin D where
  toFun p := (originalSites port (source p),p.1.2)
  invFun p := (((p.1.1,p.1.2.2),p.2),port p.1.2.1)
  left_inv _ := by simp [originalSites, source]
  right_inv _ := by simp [originalSites, source]

/-- The regrouped old width is exactly the field carried by the original
arc in its original lane. -/
abbrev groupedWidths (port : H ≃ Fin D) (w : (V × Fin D) × (H × L) → ℕ) :
    Arc (V × L) D → ℕ := Function.uncurry (DegreeRefresh.bundleWidths port w)

variable [Fintype V] [Fintype H] [Fintype L] [AddCommGroup H] [AddCommGroup L]
  (G : LiftedSlots V D (H × L)) (port : H ≃ Fin D) (w : (V × Fin D) × (H × L) → ℕ)

/-- Reindex the old wire tensor by its actual directed slots. Both endpoint
maps and the full alphabet on every arc are preserved. -/
noncomputable def originalIso :
    Network.Iso (oldWireGraph (oldPortMatching G port) (groupedWidths port w))
      (actualWireGraph G w) where
  site := originalSites port
  edge := originalEdges port
  src _ := rfl
  dst := by
    rintro ⟨⟨⟨v,l⟩,i⟩,j⟩
    change originalSites port (source (oldPortMatching G port (((v,l),i),j))) = _
    rw [oldPortMatching_apply]
    simp [originalSites, source, actualWireGraph, originalEdges]
    rfl
  payload _ := Equiv.refl _

def outputClasses :
    OutputEdge (V × L) (Fin D × Fin dH) D (d₀ - (dH + 1)) ≃
      ((V × L) × Fin D) × RefreshSlot dH d₀ where
  toFun
    | .inl p => (p,.inl 0)
    | .inr (.inl (s,j,h)) => ((s,j),.inr (.inl h))
    | .inr (.inr (p,h)) => (p,.inr (.inr h))
  invFun
    | (p,.inl _) => .inl p
    | ((s,j),.inr (.inl h)) => .inr (.inl (s,j,h))
    | (p,.inr (.inr h)) => .inr (.inr (p,h))
  left_inv e := by rcases e with p | ⟨s,j,h⟩ | ⟨p,h⟩ <;> rfl
  right_inv p := by
    rcases p with ⟨p,h | h | h⟩
    · cases Subsingleton.elim h 0
      rfl
    · rfl
    · rfl

/-- All copies of the grouped external, expander and cyclic padding arcs
biject with the numbered outgoing slots of the refreshed graph. -/
def promotedEdges (hd : dH + 1 ≤ d₀) :
    OutputEdge (V × L) (Fin D × Fin dH) D (d₀ - (dH + 1)) ≃ ActualArc V L D d₀ :=
  outputClasses.trans (arcCoordinates hd).symm

variable (P : SlotGraph (Fin D) dH) (hD : 1 < D) (hd : dH + 1 ≤ d₀)

/-- The grouped output is isomorphic to the actual lifted graph with the
widths charged in (7.3). The selected motif may use any alphabet with the
specified word encoding at each expander slot. -/
noncomputable def promotedIso (A : (V × L) → Fin D × Fin dH → Type)
    [∀ s e, Fintype (A s e)] (internal : (V × L) → Fin D × Fin dH → ℕ)
    (encode : ∀ s e, A s e ≃ Word (internal s e)) :
    Network.Iso
      (refreshOutput (bundleTarget G) (groupedWidths port w) Prod.fst (fun e ↦ (P.target e).1)
        A (d₀ - (dH + 1)))
      (actualWireGraph (degreeRefresh G P hD hd) (DegreeRefresh.actualWidths hd port w internal)) where
  site := promotedSites
  edge := promotedEdges hd
  src e := by rcases e with p | ⟨s,j,k⟩ | ⟨p,k⟩ <;> rfl
  dst := by
    rintro (⟨⟨v,l⟩,j⟩ | ⟨⟨v,l⟩,j,k⟩ | ⟨⟨⟨v,l⟩,j⟩,k⟩)
    · exact congrArg Prod.fst (degreeRefresh_external G P hD hd (v,j) l).symm
    · exact congrArg Prod.fst (degreeRefresh_internal G P hD hd v j l k).symm
    · exact congrArg Prod.fst (degreeRefresh_padding G P hD hd v j l k).symm
  payload := by
    rintro (p | ⟨s,j,k⟩ | ⟨p,k⟩)
    · change Word (∑ j, groupedWidths port w (p,j)) ≃
        Word (DegreeRefresh.newWidths hd (DegreeRefresh.bundleWidths port w) internal p
          (refreshSlots hd (.inl 0)))
      simpa [DegreeRefresh.newWidths] using Equiv.refl (Word (∑ j, groupedWidths port w (p,j)))
    · change A s (j,k) ≃ Word (DegreeRefresh.newWidths hd (DegreeRefresh.bundleWidths port w)
        internal (s,j) (refreshSlots hd (.inr (.inl k))))
      simpa [DegreeRefresh.newWidths] using encode s (j,k)
    · change Word 0 ≃ Word (DegreeRefresh.newWidths hd (DegreeRefresh.bundleWidths port w)
        internal p (refreshSlots hd (.inr (.inr k))))
      simpa [DegreeRefresh.newWidths] using Equiv.refl (Word 0)

open WireTensor

variable {R : Type*} [CommSemiring R] {I : (V × L) → Type} [∀ s, Fintype (I s)]
  (A : (s : V × L) → I s → Fin D × Fin dH → Type) [∀ s i e, Fintype (A s i e)]
  (internal : (s : V × L) → I s → Fin D × Fin dH → ℕ)
  (encode : ∀ s i e, A s i e ≃ Word (internal s i e))
  (M : ∀ s (i : I s) j, (internalDemand R (oldPortMatching G port) (groupedWidths port w) s).Basis j →
    (blockSupply (R := R) Prod.fst (fun e ↦ (P.target e).1) A s i).Basis j → R)
  (h : ∀ s, (internalDemand R (oldPortMatching G port) (groupedWidths port w) s).coeff =
    ∑ i, applyLocal (M s i) (blockSupply (R := R) Prod.fst (fun e ↦ (P.target e).1) A s i).coeff)

/-- The exact degree-refresh step on actual slot coordinates, with one
motif choice per block and the selected word widths on the refreshed graph. -/
noncomputable def actualRefreshStep : Step R (actualWireGraph G w) :=
  let step := refreshStep (bundleTarget G) (groupedWidths port w) Prod.fst
    (fun e ↦ (P.target e).1) (d₀ - (dH + 1)) (oldPortMatching G port)
    (oldPortMatching_bundle G port) A M h
  step.reindex (originalIso G port w)
    (out := fun c ↦ actualWireGraph (degreeRefresh G P hD hd)
      (DegreeRefresh.actualWidths hd port w (fun s ↦ internal s (c s))))
    (fun c ↦ promotedIso G port w P hD hd (fun s ↦ A s (c s)) (fun s ↦ internal s (c s))
      (fun s ↦ encode s (c s)))

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotBundleCount
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact number of demands per packed bundle

For a fixed bundle, Appendix C counts outgoing thin-endpoint demands in the
original outgoing numbering and incoming demands from thick endpoints in the
original incoming numbering. The tag offset and lane slot are fixed in both
enumerations, leaving only the old arc slot and its color bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

variable {V H Tag L : Type*} {d c : ℕ}
variable [AddCommGroup Tag]
variable (P : PackingData V H Tag L d c)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

variable [AddCommGroup H] [AddCommGroup L]

/-- Size of the thick–thick bundle whose payload is concatenated in §7.2. -/
theorem card_thick_bundle (hc : 2 ≤ c) (b : Site V Tag L × Fin d) :
    Fintype.card {a : Arc V H Tag L d c // a.1 = b ∧ P.thick (sourcePosition a) ∧
      P.thick (sourcePosition (P.actual a))} = 2 ^ c * d / 4 :=
  P.card_bundle_types hc b 1 1

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotOtherEnd
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_coe _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.motifLaneEquiv_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.sourceLane_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_add _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_zero _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.Compression.sourcePosition_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.Compression.translateArc_add _root_.OAI.Computability.VPVNP.Compression.translateArc_zero _root_.OAI.Computability.VPVNP.Compression.translateSite_add _root_.OAI.Computability.VPVNP.Compression.translateSite_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placements of the D endpoint

At any site in either layout, D can arise at the thick end of a mixed wire
in either direction, or at the destination of an old thin–thin wire. Each
of these three cases contributes `d*K/4` incidences. In the last case the
bundle used to place D is its own bundle, which can differ from C's.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

variable {V H Tag L : Type*} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

omit [AddCommGroup H] in
theorem place_thin (l : Bool) (a : Arc V H Tag L d c) (h : ¬ P.srcThick a) :
    P.placement l (sourcePosition a) =
      (P.layoutPorts l (P.assignedBundle (sourcePosition a))).1 := by
  cases l <;> simp [placement, layoutPorts, srcThick] at h ⊢ <;> simp [h]

theorem place_source (l : Bool) (m : P.Motif) (h : P.srcThick m.val) :
    P.roleD l m = m.val.1.1 := by
  unfold roleD D
  rw [ite_eq_left h]
  unfold placement
  rw [ite_eq_left h]
  rfl

theorem place_target (l : Bool) (m : P.Motif) (hs : ¬ P.srcThick m.val)
    (ht : P.srcThick (P.actual m.val)) : P.roleD l m = (P.actual m.val).1.1 := by
  unfold roleD D
  rw [ite_eq_right hs]
  unfold placement
  rw [ite_eq_left ht]
  rfl

def dCases (l : Bool) (s : Site V Tag L) :
    {m : P.Motif // P.roleD l m = s} ≃
      {a : Arc V H Tag L d c // (P.srcThick a ∧ ¬ P.srcThick (P.actual a)) ∧ a.1.1 = s} ⊕
      {a : Arc V H Tag L d c // (¬ P.srcThick a ∧ P.srcThick (P.actual a)) ∧
        (P.actual a).1.1 = s} ⊕
      {a : Arc V H Tag L d c // (¬ P.srcThick a ∧ ¬ P.srcThick (P.actual a)) ∧
        (P.layoutPorts l (P.assignedBundle (sourcePosition (P.actual a)))).1 = s} where
  toFun m :=
    if hs : P.srcThick m.1.1 then .inl ⟨m.1.1, ⟨hs, fun ht ↦ m.1.2 ⟨hs,ht⟩⟩,
      (P.place_source l m.1 hs).symm.trans m.2⟩
    else if ht : P.srcThick (P.actual m.1.1) then .inr (.inl ⟨m.1.1, ⟨hs, ht⟩,
      (P.place_target l m.1 hs ht).symm.trans m.2⟩)
    else .inr (.inr ⟨m.1.1, ⟨hs, ht⟩, by
      simpa [roleD, D, hs, P.place_thin l _ ht] using m.2⟩)
  invFun
    | .inl a =>
      let m : P.Motif := ⟨a.1, fun h ↦ a.2.1.2 h.2⟩
      ⟨m, (P.place_source l m a.2.1.1).trans a.2.2⟩
    | .inr (.inl a) =>
      let m : P.Motif := ⟨a.1, fun h ↦ a.2.1.1 h.1⟩
      ⟨m, (P.place_target l m a.2.1.1 a.2.1.2).trans a.2.2⟩
    | .inr (.inr a) => ⟨⟨a.1, fun h ↦ a.2.1.1 h.1⟩, by
        simpa [roleD, D, a.2.1.1, P.place_thin l _ a.2.1.2] using a.2.2⟩
  left_inv m := by
    by_cases hs : P.srcThick m.1.1 <;> by_cases ht : P.srcThick (P.actual m.1.1) <;> simp [hs, ht]
  right_inv a := by
    rcases a with a | (a | a) <;> simp [a.2.1.1, a.2.1.2]

variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable [Fintype V] [Fintype Tag] [Fintype H] [Fintype L]

/-- Both layouts give exactly `dQ` occurrences of D at every new position. -/
theorem card_roleD (hc : 2 ≤ c) (l : Bool) (s : Site V Tag L) :
    Fintype.card {m : P.Motif // P.roleD l m = s} = d * (3 * (2 ^ c * d) / 4) := by
  rw [Fintype.card_congr (P.dCases l s), Fintype.card_sum, Fintype.card_sum]
  rw [count_bySlot (fun a : Arc V H Tag L d c ↦ a.1)
        (fun a ↦ P.srcThick a ∧ ¬ P.srcThick (P.actual a)) s _ (P.count_mixedOut hc),
      count_bySlot (fun a : Arc V H Tag L d c ↦ (P.actual a).1)
        (fun a ↦ ¬ P.srcThick a ∧ P.srcThick (P.actual a)) s _ (P.count_mixedIn hc),
      count_bySlot (fun a ↦ P.layoutPorts l (P.assignedBundle (sourcePosition (P.actual a))))
        (fun a ↦ ¬ P.srcThick a ∧ ¬ P.srcThick (P.actual a)) s _ (P.count_thinIn l)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [pow_add, Nat.add_sub_cancel_left]
  have h : (2:ℕ) ^ 2 * 2 ^ k * d = 4 * (d * 2 ^ k) := by ring
  rw [h]
  have ht : 3 * (4 * (d * 2 ^ k)) / 4 = 3 * (d * 2 ^ k) := by omega
  rw [ht, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  ring

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotSeparation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separation of the three bases in each shrinking motif

Appendix C of *VP and VNP differ over every field* assigns one base and
tag to each packed position. Both layouts keep the three roles of a motif
at distinct such pairs. The binary tag group makes an arc displacement
the same in both directions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {V H Tag L : Type*} {d c : ℕ}

namespace PackingData

variable [AddCommGroup H] [AddCommGroup Tag] [Module (ZMod 2) Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

theorem motifTagConditions (m : P.Motif)
    (hφ : P.slots.ValidTagOffsets P.tagShift P.offset) :
    ∃ t, (P.D m).1.2.1 = (P.C m).1.2.1 + t ∧
      (∀ a, P.offset (P.C m).1.1 ≠ t + tagIncrement P.tagShift (P.C m).1.1 a) ∧
      ∀ a b, P.offset (P.C m).1.1 + P.offset (P.D m).1.1 ≠ t +
        tagIncrement P.tagShift (P.C m).1.1 a + tagIncrement P.tagShift (P.D m).1.1 b := by
  let e := (m.val.1.1.1, m.val.1.2)
  obtain ⟨hout, hin, hpair⟩ := hφ e
  refine ⟨P.tagShift e, ?_⟩
  by_cases hs : P.thick (sourcePosition m.val)
  · simp only [D, C, ite_eq_left hs]
    refine ⟨?_, hin, ?_⟩
    · change m.val.1.1.2.1 = m.val.1.1.2.1 + P.tagShift e + P.tagShift e
      rw [add_assoc, ZModModule.add_self, add_zero]
    · intro a b
      change P.offset (P.slots.target e).1 + P.offset e.1 ≠ P.tagShift e +
        tagIncrement P.tagShift (P.slots.target e).1 a + tagIncrement P.tagShift e.1 b
      simpa only [add_comm, add_left_comm, add_assoc] using hpair b a
  · simp only [D, C, ite_eq_right hs]
    exact ⟨rfl, hout, hpair⟩

/-- Excluding the unary and binary shifts keeps either bundle tag distinct
from the placed tag of the other endpoint, for each choice of layout. -/
theorem tag_ne_placed (m : P.Motif) (layout : Bool)
    (hφ : P.slots.ValidTagOffsets P.tagShift P.offset) (a : Option (Fin d)) :
    (P.C m).1.2.1 + (P.offset (P.C m).1.1 + tagIncrement P.tagShift (P.C m).1.1 a) ≠
      (P.roleD layout m).2.1 := by
  obtain ⟨t, htag, hsingle, hpair⟩ := P.motifTagConditions m hφ
  by_cases hd : P.thick (P.D m)
  · rw [roleD, placement, ite_eq_left hd, htag]
    intro he
    exact hsingle a ((eq_sub_iff_add_eq.mpr (add_left_cancel he)).trans (ZModModule.sub_eq_add ..))
  · have placed : ∃ b, (P.roleD layout m).2.1 = (P.D m).1.2.1 +
          (P.offset (P.D m).1.1 + tagIncrement P.tagShift (P.D m).1.1 b) := by
      cases layout with
      | false =>
        refine ⟨none, ?_⟩
        rw [roleD, placement, ite_eq_right hd]
        change _ = _ + (_ + 0)
        rw [add_zero]
        rfl
      | true =>
        refine ⟨some (P.slotLabel (P.D m).2.2), ?_⟩
        rw [roleD, placement, ite_eq_right hd]
        exact add_assoc ..
    obtain ⟨b, hb⟩ := placed
    rw [hb, htag, add_assoc (P.C m).1.2.1 t]
    intro he
    have h := add_left_cancel he
    let u := P.offset (P.C m).1.1
    let v := P.offset (P.D m).1.1
    let s := tagIncrement P.tagShift (P.C m).1.1 a
    let r := tagIncrement P.tagShift (P.D m).1.1 b
    change u + s = t + (v + r) at h
    apply hpair a b
    change u + v = t + s + r
    calc
      u + v = (u + v) + (s + s) := by rw [ZModModule.add_self, add_zero]
      _ = (u + s) + (v + s) := by ac_rfl
      _ = (t + (v + r)) + (v + s) := by rw [h]
      _ = (t + s + r) + (v + v) := by ac_rfl
      _ = t + s + r := by rw [ZModModule.add_self, add_zero]

/-- The packed bases of the three roles are pairwise distinct in every
motif, simultaneously for the source and target layouts. -/
theorem distinct_roleBases (hφ : P.slots.ValidTagOffsets P.tagShift P.offset)
    (layout : Bool) (m : P.Motif) :
    packedBase (P.roleA m) ≠ packedBase (P.roleB m) ∧
    packedBase (P.roleA m) ≠ packedBase (P.roleD layout m) ∧
    packedBase (P.roleB m) ≠ packedBase (P.roleD layout m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact P.slots.ends_ne ((P.C m).1.1, P.slotLabel (P.C m).2.2) (congrArg Prod.fst h).symm
  · intro h
    apply P.tag_ne_placed m layout hφ none
    change _ + (_ + 0) = _
    rw [add_zero]
    exact congrArg Prod.snd h
  · intro h
    apply P.tag_ne_placed m layout hφ (some (P.slotLabel (P.C m).2.2))
    rw [← add_assoc]
    exact congrArg Prod.snd h

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PackingLanes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing and consuming binary lane coordinates

Appendix C uses one bit per base color, enough bits to index an outgoing
slot, and a tag large enough for the greedy exclusions. All three block
lengths depend only on the degree. The remaining coordinates are arbitrary.
The input may have any displacement on any directed base arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {V : Type*} {a g : ℕ}

variable [Finite V] (G : LiftedSlots V (2 ^ a) (BitWord (packingLaneBits a g)))

/-- Position count before packing is `K` times the new count. The tag moves
into the base, while the color and slot fields are removed. -/
theorem packing_position_count (V : Type*) [Fintype V] (a g : ℕ) :
    Fintype.card (V × BitWord (packingLaneBits a g)) =
      (2 ^ (2 * 2 ^ a + 1) * 2 ^ a) * Fintype.card (Site V (BitWord (packingTagBits (2 ^ a)))
        (BitWord g)) := by
  simp only [packingLaneBits, Site, BitWord, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, pow_add]
  ring

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree and lane states of the compressor

A state retains the actual slots, their binary displacements and the width
of every individual wire. A substep specifies one such output per admitted
term of its local tensor identity. These types let Section 7.4 compose the
shrinking and degree-refresh identities even when the next topology depends
on all term choices made so far.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel

variable {a b g n : ℕ}

namespace State

/-- Number of processor positions, including all lanes at each base vertex. -/
def positions (X : State a g) : ℕ := Fintype.card (X.Base × BitWord g)

/-- Energy at the normalized mass of a single directed arc. -/
noncomputable def energy (X : State a g) : ℝ :=
  ∑ e, (X.width e : ℝ) ^ 2 / (1 / ((X.positions : ℝ) * (2 ^ a : ℕ)))

end State

/-- A local tensor identity whose output at each choice has the indicated
degree and lane count. -/
structure StatePass (R : Type*) [CommSemiring R] (X : State a g) (b n : ℕ) where
  /-- The network step expressing each input wire-tensor coefficient as the sum of the term
  values at the same half-wire assignment. -/
  step : Step R X.network
  /-- Output compression state for the network of each chosen term. -/
  next : step.Choice → State b n
  output_eq : ∀ i, (step.term i).output = (next i).network

/-- An exact computation with the same final degree and remaining lane
count for every sequence of admitted choices. -/
inductive StateExecution (R : Type*) [CommSemiring R] (b n : ℕ) :
    {a g : ℕ} → State a g → Type _
  | done (X : State b n) : StateExecution R b n X
  | more {a g a' g'} {X : State a g} (p : StatePass R X a' g')
      (tail : ∀ i, StateExecution R b n (p.next i)) : StateExecution R b n X

namespace StateExecution

variable {R : Type*} [CommSemiring R] {X : State a g}

/-- Only the motif choices are part of the path. The kernel contractions
sum over their hidden wire coordinates separately. -/
def Choices {a g : ℕ} {X : State a g} : StateExecution R b n X → Type
  | .done _ => Unit
  | .more p tail => (i : p.step.Choice) × (tail i).Choices

/-- Output topology and widths determined by the choices. -/
def finalState {a g : ℕ} {X : State a g} (P : StateExecution R b n X) : P.Choices → State b n :=
  match P with
  | .done X => fun _ => X
  | .more _ tail => fun z => (tail z.1).finalState z.2

/-- Continue each admitted term independently. -/
def bind {b' n' a g : ℕ} {X : State a g} (P : StateExecution R b n X)
    (f : (z : P.Choices) → StateExecution R b' n' (P.finalState z)) :
    StateExecution R b' n' X :=
  match P with
  | .done _ => f ()
  | .more p tail => .more p fun i => (tail i).bind fun z => f ⟨i,z⟩

/-- Every final state of a continuation is reached by a path of the initial
execution followed by a path of the chosen continuation. -/
theorem forall_final_bind {b' n' : ℕ} (P : StateExecution R b n X)
    (f : (z : P.Choices) → StateExecution R b' n' (P.finalState z))
    (pred : State b' n' → Prop) (h : ∀ z y, pred ((f z).finalState y)) :
    ∀ y, pred ((P.bind f).finalState y) := by
  induction P with
  | done X => exact h ()
  | more p tail ih => exact fun y => ih y.1 (fun z => f ⟨y.1,z⟩) (fun z => h ⟨y.1,z⟩) y.2

end StateExecution
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {k : Type*} {N Y : Network}

/-- The same finite placement fiber occurs in `Term.pushWitness`. -/
abbrev Term.Preimage (t : Term k N) (v : t.output.Site) := {u : N.Site // v = t.place u}

end NetworkKernel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PackedSwitches
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

def packed (g l : ℕ) : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l) ≃ BitWord g × Fin (2^l) :=
  (Fin.appendEquiv g l).symm.trans
    (((Equiv.refl (Fin g)).arrowCongr finTwoEquiv.symm).prodCongr (RAMSerialization.wordBits l).symm)

def lane {g l : ℕ} (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) := (packed g l x).1

def shift (g j : ℕ) (flip : Bool) : BitWord g :=
  fun i => if flip = true ∧ j = i.val then 1 else 0

variable {m a g l : ℕ}

/-- Each stage advances the cyclic base coordinate regardless of its port. -/
def slots (stages : Fin (m+2) → Bool × ℕ) (a g : ℕ) :
    LiftedSlots (Fin (m+2)) (2^a) (BitWord g) where
  base.target := (finRotate _).prodCongr (Equiv.refl _)
  base.ends_ne p he := by
    have eq : finRotate (m+2) p.1 = p.1 := he
    rw [finRotate_apply] at eq
    have z : (1 : Fin (m+2)) = 0 := add_left_cancel (a := p.1) (by simp at eq)
    have := congrArg Fin.val z
    simp at this
  displacement p := shift g (stages p.1).2 (decide (p.2.val = 1))

/-- Packed words on the two used ports, including when the mask on both
ports is zero. Every parallel padding port has the unique empty payload. -/
def state (stages : Fin (m+2) → Bool × ℕ) (a g l : ℕ) : State a g where
  Base := Fin (m+2)
  baseFintype := inferInstance
  baseNonempty := inferInstance
  baseIndex := finCongr (Fintype.card_fin _).symm
  slots := slots stages a g
  width e := if e.1.2.val < 2 then 2^l else 0

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchChecks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

abbrev site (m g : ℕ) := Fin (m+2) × BitWord g

def addressAt (v : BitWord g) (s : Fin (2^l)) := (packed g l).symm (v,s)

@[simp] theorem lane_addressAt (v : BitWord g) (s : Fin (2^l)) : lane (addressAt v s) = v := by
  simp [lane,addressAt]

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FormulaLanes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def portOffset (e : End F) : Fin (2^(r+2)) := (packed g (r+2) (addresses F fit width e)).2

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

abbrev Code := List (Op 8 0)
variable {w : ℕ}

def fetchOne : Code :=
  [.read 7 3, .read 7 7, .binary .bitXor 4 4 7, .binary .add 3 3 1]

def fetch : ℕ → Code
  | 0 => []
  | n + 1 => fetchOne ++ fetch n

/-- The unsigned quotient of a word by itself tests whether it is nonzero.
The product in register 6 stays one precisely while every comparison differs. -/
def compareWord : Code :=
  [.binary .sub 5 2 4, .binary .div 5 5 5, .binary .mul 6 6 5]

def scan (arity : ℕ) : ℕ → Code
  | 0 => []
  | n + 1 => [.constant 4 0] ++ fetch arity ++ compareWord ++ scan arity n

def pass (arity n : ℕ) : Code :=
  [.copy 3 0, .copy 6 1] ++ scan arity n ++
    [.binary .sub 6 1 6, .binary .add 2 2 6]

def passes (arity n : ℕ) : ℕ → Code
  | 0 => []
  | j + 1 => pass arity n ++ passes arity n j

/-- Register 0 holds the first descriptor address. The other input registers
may contain arbitrary values. Register 2 returns the least missing index. -/
def choose (arity n : ℕ) : List (Op 8 0) :=
  [.constant 1 1, .constant 2 0] ++ passes arity n n


/-- A visitor's header contains the label destination and the next vertex's
header address. The forbidden operand rows immediately follow that header. -/
def visitHead : Code :=
  [.stateWord 0, .constant 1 1, .binary .add 0 0 1, .binary .add 0 0 1]

def visitTail : Code :=
  [.stateWord 7, .read 5 7, .constant 1 1, .binary .add 7 7 1, .read 4 7, .write 5 2]

/-- Instructions for one greedy vertex visit, loading its record, choosing a label that passes
the forbidden-expression tests, and advancing the cursor. -/
def visitCode (arity n : ℕ) : List (Op 8 0) := visitHead ++ choose arity n ++ visitTail

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedySlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor rows for the greedy vertex scan

Each record lists addresses of the fields needed for its comparisons.
The pointer-row invariant is independent of the current partial assignment.
Reading through those pointers in the native template recovers the forbidden
indices of the mathematical scan, including at as-yet unassigned neighbors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.SlotGraph

variable {w : ℕ}

variable {V : Type*} {d : ℕ}

/-- Local exclusions come first, followed by all pairs of increments. -/
def tagTests (d : ℕ) : List (TagTests d) :=
  incidences d ×ˢ ((increments d).map Sum.inl ++ (increments d ×ˢ increments d).map Sum.inr)

@[simp] theorem tagTests_length (d : ℕ) :
    (tagTests d).length = 2 * d * ((d + 1) + (d + 1) ^ 2) := by
  simp [tagTests, List.length_product, increments, pow_two]
  exact Or.inl (by ring)

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyInit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Emitting greedy operand rows from the level's slot tables

Outgoing and incoming mate arrays are indexed by `vertex * degree + port`.
Each cell contains the packed vertex and port at the opposite incidence.
Displacements use the outgoing slot index. Labels use the vertex index.
The row initializer reads exactly one mate, obtains the neighbor by division,
and writes the one or four operand addresses used by the greedy visitor.

Registers 0–7 carry the vertex index, destination cursor, degree, outgoing
and incoming table bases, displacement base, assignment base and zero cell.
The finite public table holds the local slot numbers and is common to all
vertices and all compression levels of the same degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.SlotGraph

variable {V : Type*} {N w d : ℕ}

/-- List the four operands for a tag exclusion, padding a local test with two zero operands or
including the neighbor's label for a two-end test. -/
def tagOperands : TagTests d → List (Operand d)
  | (_, .inl a) => [.arc, localIncrement false a, .zero, .zero]
  | ((out, _), .inr (a, b)) =>
    [.arc, localIncrement (!out) a, localIncrement out b, .neighborLabel]

/-- Compile the shared endpoint and directed displacement index. -/
def loadMate (out : Bool) (i : Fin d) : List (Op 13 (d+1)) :=
  [.constant 11 1, .publicWord 10 i.castSucc, .binary .mul 8 0 2, .binary .add 8 8 10,
   .binary .add 9 (if out then 3 else 4) 8, .read 9 9, .copy 8 (if out then 8 else 9),
   .binary .div 9 9 2]

def valueCode : Operand d → List (Op 13 (d+1))
  | .zero => [.copy 10 7]
  | .arc => [.binary .add 10 5 8]
  | .neighborLabel => [.binary .add 10 6 9]
  | .increment remote i =>
    [.binary .mul 10 (if remote then 9 else 0) 2, .publicWord 12 i.castSucc,
     .binary .add 10 10 12, .binary .add 10 5 10]

/-- Emit the computed operand address at the row cursor and advance the cursor by one word. -/
def emitOperand (a : Operand d) : List (Op 13 (d+1)) :=
  valueCode a ++ [.write 1 10, .binary .add 1 1 11]

/-- Initialize one operand row by reading the selected port's mate and emitting the requested
operand addresses in order. -/
def initRow (t : Bool × Fin d) (args : List (Operand d)) : List (Op 13 (d+1)) :=
  loadMate t.1 t.2 ++ args.flatMap emitOperand

/-- Concatenate the native row initializers in the order of the supplied incidence rows. -/
def initRows (rows : OperandRows d) : List (Op 13 (d+1)) :=
  rows.flatMap fun row => initRow row.1 row.2

/-- Enumerate the four-operand rows for all tag exclusions of a degree-`d` vertex. -/
def tagOperandRows (d : ℕ) : OperandRows d :=
  (tagTests d).map (fun t => (t.1, tagOperands t))

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CursorPadding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Zero-width parallel slots of the cursor network

Section 12 pads the two original arcs to the compressor's prescribed degree
by making extra copies of the no-flip arc. Each copy carries a singleton
alphabet. Distinct copies retain distinct slot numbers at both endpoints.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CursorNetwork

open CursorRouting NetworkKernel

variable {S : Type} [Fintype S] {D p : ℕ}

variable {bits : S → ℕ}

/-- The slot permutation advances the cursor and preserves the slot number.
Thus incoming copies and outgoing copies are independently numbered at every site. -/
def paddedSlotGraph (D p : ℕ) (hD : 1 < D) : Compression.SlotGraph (Position D) (2 + p) where
  target :=
    { toFun := fun vi ↦ (head (vi.1.1, vi.1.2, slotSide vi.2), vi.2)
      invFun := fun vi ↦
        let e := incomingArc vi.1 (slotSide vi.2)
        ((e.1, e.2.1), vi.2)
      left_inv := by
        rintro ⟨⟨j,x⟩,i⟩
        have : NeZero D := ⟨by omega⟩
        have he := incomingArc_head (j,x,slotSide i)
        exact congrArg (fun e : Arc D ↦ ((e.1,e.2.1), i)) he
      right_inv := by
        rintro ⟨v,i⟩
        have : NeZero D := ⟨by omega⟩
        exact congrArg (fun u : Position D ↦ (u,i)) (head_incomingArc v (slotSide i)) }
  ends_ne := fun vi he ↦ rotate_ne_self hD vi.1.1 (congrArg Prod.fst he)

@[simp] theorem paddedSlotGraph_target (hD : 1 < D) (v : Position D) (i : Fin (2 + p)) :
    (paddedSlotGraph D p hD).target (v, i) = (head (v.1, v.2, slotSide i), i) := rfl

end CursorNetwork

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WidthRounding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer wire widths in the shrinking step

Section 7.2 of *VP and VNP differ over every field* divides a bundled wire
into equal-mass slots. An integral width `b` splits into slots of widths
`b / q` and `b / q + 1`. The excess in the sum of squares is exactly
`r * (q - r) / q`, where `r` is the remainder, and hence is at most `q / 4`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open scoped BigOperators

/-- Exact sum of squared widths, expressed as the fractional optimum plus the
rounding error. -/
theorem sum_splitWidth_sq (b q : ℕ) (hq : 0 < q) :
    ∑ i : Fin q, (splitWidth b q i : ℝ) ^ 2 =
      (b : ℝ) ^ 2 / q + (b % q : ℕ) * ((q : ℝ) - (b % q : ℕ)) / q := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hb : (b : ℝ) = (q : ℝ) * (b / q : ℕ) + (b % q : ℕ) := by
    exact_mod_cast (Nat.div_add_mod b q).symm
  rw [sum_splitWidth_apply (fun w : ℕ => (w : ℝ) ^ 2) b q hq, hb]
  simp only [nsmul_eq_mul, Nat.cast_sub (Nat.mod_lt _ hq).le, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- The error from rounding all the widths is at most one quarter per slot. -/
theorem sum_splitWidth_sq_le (b q : ℕ) (hq : 0 < q) :
    ∑ i : Fin q, (splitWidth b q i : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 / q + q / 4 := by
  rw [sum_splitWidth_sq _ _ hq]
  apply add_le_add_right
  apply (div_le_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mpr
  nlinarith [sq_nonneg ((q : ℝ) / 2 - (b % q : ℕ))]

/-- With mass `p` per slot, the energy penalty for integral splitting is at
most `q / (4*p)`. This applies to both subdivisions in Section 7.2. -/
theorem splitWidth_energy_le (b q : ℕ) (hq : 0 < q) (p : ℝ) (hp : 0 < p) :
    ∑ i : Fin q, (splitWidth b q i : ℝ) ^ 2 / p ≤ (b : ℝ) ^ 2 / (q * p) + q / (4 * p) := by
  rw [← Finset.sum_div]
  calc
    _ ≤ ((b : ℝ) ^ 2 / q + q / 4) / p :=
      div_le_div_of_nonneg_right (sum_splitWidth_sq_le _ _ hq) hp.le
    _ = _ := by rw [add_div, div_div, div_div]

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotDemandEnergy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_coe _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.motifLaneEquiv_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.sourceLane_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_add _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_zero _root_.OAI.Computability.VPVNP.Compression.sourcePosition_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.Compression.translateArc_add _root_.OAI.Computability.VPVNP.Compression.translateArc_zero _root_.OAI.Computability.VPVNP.Compression.translateSite_add _root_.OAI.Computability.VPVNP.Compression.translateSite_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Energy of the packed demand wires

The first inequality of §7.2 charges every actual wire exactly once. In a
thick–thick bundle the old payloads are concatenated and divided as evenly
as possible among its assigned motifs. Each remaining wire retains its old
width in the CD demand of its motif.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

variable {V H Tag L : Type*} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Number of thick–thick wires over each original bundle. -/
theorem card_thick_fiber (hc : 2 ≤ c) (b : Site V Tag L × Fin d) :
    Fintype.card {a : P.ThickWire // a.1.1 = b} = 2 ^ c * d / 4 := by
  let e : {a : P.ThickWire // a.1.1 = b} ≃ {a : Arc V H Tag L d c //
    a.1 = b ∧ P.thick (sourcePosition a) ∧ P.thick (sourcePosition (P.actual a))} :=
    { toFun := fun a ↦ ⟨a.1.1, a.2, a.1.2⟩
      invFun := fun a ↦ ⟨⟨a.1,a.2.2⟩,a.2.1⟩ }
  exact (Fintype.card_congr e).trans (P.card_thick_bundle hc b)

/-- The bundle's perfect fractional division inherits the total old mass.
Integral division incurs at most Q/(4(p/3)) additional energy. -/
theorem bundle_energy_le (hc : 2 ≤ c) (hd : 0 < d) (number : P.BundleNumbering)
    (w : Arc V H Tag L d c → ℕ) {p : ℝ} (hp : 0 < p) (b : Site V Tag L × Fin d) :
    ∑ m : {m : P.Motif // P.bundle m = b}, (P.abWidth number w m.1 : ℝ) ^ 2 / (p / 3) ≤
      ∑ a : {a : P.ThickWire // a.1.1 = b}, (w a.1.1 : ℝ) ^ 2 / p +
        pieceCount d c / (4 * (p / 3)) := by
  have hs := Finset.sq_sum_div_le_sum_sq_div Finset.univ
    (fun a : {a : P.ThickWire // a.1.1 = b} ↦ (w a.1.1 : ℝ))
    (g := fun _ ↦ p) (fun _ _ ↦ hp)
  have hm : (pieceCount d c : ℝ) * (p / 3) = (↑(2 ^ c * d / 4 : ℕ) : ℝ) * p := by
    rw [(pieces_arithmetic hc hd).1, Nat.cast_mul, Nat.cast_ofNat]
    ring
  simp only [Finset.sum_const, Finset.card_univ, P.card_thick_fiber hc, nsmul_eq_mul] at hs
  simp_rw [P.abWidth_at number w b]
  rw [(number b).sum_comp (fun i ↦ (splitWidth (P.bundleWidth w b) (pieceCount d c) i : ℝ) ^ 2 /
    (p / 3))]
  calc
    _ ≤ (P.bundleWidth w b : ℝ) ^ 2 / (pieceCount d c * (p / 3)) +
        pieceCount d c / (4 * (p / 3)) :=
      splitWidth_energy_le _ _ (pieces_arithmetic hc hd).2 _ (by positivity)
    _ ≤ _ := by rw [hm]; exact add_le_add_left (by simpa [bundleWidth] using hs) _

/-- Total demand energy at the actual masses p/3 and p, before any supply
substitution. The last term is the per-bundle integral rounding cost. -/
theorem demand_energy_le (hc : 2 ≤ c) (hd : 0 < d) (number : P.BundleNumbering)
    (w : Arc V H Tag L d c → ℕ) {p : ℝ} (hp : 0 < p) :
    (∑ m : P.Motif, ((P.abWidth number w m : ℝ) ^ 2 / (p / 3) + (w m.1 : ℝ) ^ 2 / p)) ≤
      (∑ a : Arc V H Tag L d c, (w a : ℝ) ^ 2 / p) +
        Fintype.card (Site V Tag L × Fin d) * (pieceCount d c : ℝ) / (4 * (p / 3)) := by
  let E := fun a : Arc V H Tag L d c ↦ (w a : ℝ) ^ 2 / p
  have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ P.bundle_energy_le hc hd number w hp b)
  rw [Fintype.sum_fiberwise P.bundle (fun m ↦ (P.abWidth number w m : ℝ) ^ 2 / (p / 3)),
    Finset.sum_add_distrib, Fintype.sum_fiberwise (fun a : P.ThickWire ↦ a.1.1)
      (fun a ↦ (w a.1 : ℝ) ^ 2 / p)] at h
  have hall : (∑ a : P.ThickWire, E a.1) + (∑ m : P.Motif, E m.1) = ∑ a, E a :=
    Fintype.sum_subtype_add_sum_subtype _ E
  rw [Finset.sum_add_distrib]
  change _ + (∑ m : P.Motif, E m.1) ≤ (∑ a, E a) + _
  rw [← hall, add_right_comm]
  apply add_le_add_left
  simpa [Finset.sum_const, mul_div_assoc] using h

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCursorWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact binary arithmetic of a level-zero descriptor visit

Decode the three mixed-radix quotients of the persistent row. The two integer
divisions of the slot gate select respectively the flip slot and the genuine
payload slots. Splitting the one-bit mask by the low-block radix gives the
base translation and the remaining-lane displacement in the cursor state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CursorRAM

open BurstRAM BurstRAM.PrivateRAM CursorNetwork

variable {w : ℕ}

/-- Encode a natural cursor parameter as a machine word by reduction modulo the word modulus. -/
abbrev encode (w : ℕ) (n : ℕ) : Word w := Fin.ofNat (2 ^ w) n

end CompressorRecords.CursorRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IncidenceProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform bit programs for all six initial graph columns -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence

open IntegerMultiplication Code Bits Carry Staff Strip
open scoped Classical
noncomputable section

def xorWords (q : _root_.OAI.Computability.IntegerMultiplication.Bits.Word × _root_.OAI.Computability.IntegerMultiplication.Bits.Word) := (zipSafe false false q).map (fun p => p.1 ^^ p.2)

theorem xorWords_poly : Poly xorWords :=
  (easy_zipSafe false false Easy.identity).poly.compose
    (Poly.maps _ (Easy.finite (fun p : Bool × Bool => p.1 ^^ p.2)).poly)

theorem xorValue (x y : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) : value (xorWords (x,y)) = value x ^^^ value y := by
  have eq (a b : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) (len : a.length=b.length) :
      value ((a.zip b).map fun p => p.1 ^^ p.2) = value a ^^^ value b := by
    induction a generalizing b with
    | nil => cases b <;> simp_all
    | cons c a ih =>
      cases b with
      | nil => simp at len
      | cons e b =>
        have tail := ih b (by simpa using len)
        change digit (c ^^ e)+2*value ((a.zip b).map fun t => t.1 ^^ t.2) = (digit c+2*value a) ^^^ (digit e+2*value b)
        rw [tail]
        have step (b : Bool) (n : ℕ) : digit b+2*n = Nat.bit b n := by cases b <;> simp [Nat.bit_val,Nat.add_comm]
        simp only [step]
        apply Nat.eq_of_testBit_eq
        intro j
        cases j <;> simp only [Nat.testBit_xor,Nat.testBit_bit_zero,Nat.testBit_bit_succ]
  have := eq (x++List.replicate y.length false) (y++List.replicate x.length false) (by simp [Nat.add_comm])
  simpa only [xorWords,zipSafe,value_append,zeroes,mul_zero,add_zero] using this

theorem xorFigure {I : Type} {reg : Regime I} {f g : I → ℕ} (a : Figure reg f) (b : Figure reg g) :
    Figure reg (fun i => f i ^^^ g i) := a.lift2 b xorWords_poly xorValue

theorem chooseEq {I : Type} {reg : Regime I} {f g x y : I → ℕ} (a : Figure reg f) (b : Figure reg g)
    (u : Figure reg x) (v : Figure reg y) : Figure reg (fun i => if f i = g i then x i else y i) := by
  have H := v.variant (v.variant u (b.compare_ a)) (a.compare_ b)
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  rcases lt_trichotomy (f i) (g i) with lt | eq | gt
  · simp [lt,ne_of_lt lt]
  · simp [eq]
  · simp [not_lt_of_gt gt,gt,ne_of_gt gt]

/-- Unary lane and offset exponents, followed by the binary row index. -/
abbrev Query := Tally × Tally × _root_.OAI.Computability.IntegerMultiplication.Bits.Word
abbrev reg : Regime Query := ⟨size,send,Dom.base _⟩

/-- The program returns the numerical contents of a cell without materializing
a tensor or searching the full payload space. Its time is polynomial in the
unary parameters and the binary row length, also on malformed inputs. -/
theorem column_program (a : ℕ) (c : Fin 6) :
    ∃ read : Query → _root_.OAI.Computability.IntegerMultiplication.Bits.Word, Poly read ∧ ∀ q,
      value (read q) = column a q.1.length q.2.1.length c (value q.2.2) := by
  have g : Realizes reg (fun q => q.1.length) := by
    change Poly (fun q : Query => tally q.1.length)
    simpa only [recover_tally] using (Easy.fst (X:=Tally) (Y:=Tally × _root_.OAI.Computability.IntegerMultiplication.Bits.Word)).poly
  have r : Realizes reg (fun q => q.2.1.length) := by
    change Poly (fun q : Query => tally q.2.1.length)
    simpa only [recover_tally] using (Easy.snd (X:=Tally) |>.compose (Easy.fst (Y:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word))).poly
  have row : Figure reg (fun q => value q.2.2) := ⟨_,(Easy.snd.compose Easy.snd).poly,fun _ => rfl⟩
  let zero := Figure.natural (r:=reg) 0
  let one := Figure.natural (r:=reg) 1
  let two := Figure.natural (r:=reg) 2
  let D := Figure.natural (r:=reg) (2^a)
  let V := two.repeated g
  let depth := g.plus (r.plus (Realizes.fix 2))
  let d := Figure.of_spoken depth
  let i := row.quotients D
  let p := row.modded D
  let base := i.quotients V
  let x := i.modded V
  have nxt {z : Query → ℕ} (h : Figure reg z) : Figure reg (fun t => nextStage (t.1.length+(t.2.1.length+2)) (z t)) :=
    chooseEq (h.added one) (two.multiplied d) zero (h.added one)
  have prev {z : Query → ℕ} (h : Figure reg z) : Figure reg (fun t => prevStage (t.1.length+(t.2.1.length+2)) (z t)) :=
    chooseEq h zero ((two.multiplied d).subtracted one) (h.subtracted one)
  have axisF {z : Query → ℕ} (h : Figure reg z) : Figure reg (fun t => axis (t.1.length+(t.2.1.length+2)) (z t)) :=
    h.variant (((two.multiplied d).subtracted one).subtracted h) (h.compare_ d)
  have maskF {z : Query → ℕ} (h : Figure reg z) :
      Figure reg (fun t => mask t.1.length (z t) (value t.2.2%2^a)) := by
    let power := ((Figure.of_spoken (g.minused (Realizes.fix 1))).subtracted h)
    have bound := (diameter _ g).mono fun q => (Nat.sub_le (q.1.length-1) (z q)).trans (Nat.sub_le _ _)
    have H := chooseEq p one ((two.repeated (power.pay bound)).variant zero (h.compare_ (Figure.of_spoken g))) zero
    convert H using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    dsimp only [mask]
    split_ifs <;> simp_all
  change Figure reg _
  fin_cases c
  · exact ((nxt i).multiplied D).added p
  · exact ((prev i).multiplied D).added p
  · exact maskF (axisF i)
  · exact ((((nxt base).multiplied V).added (xorFigure x (maskF (axisF base)))).multiplied D).added p
  · exact ((((prev base).multiplied V).added (xorFigure x (maskF (axisF (prev base))))).multiplied D).added p
  · exact (two.repeated (r.plus (Realizes.fix 2))).variant zero (p.compare_ two)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence
end

section
-- module Solutions.OAIQ684.VPVNP_LiveStageLinkRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing a linked native stage

The dispatcher adds one external read per call. Within the selected component,
registers, private memory, the persistent word and all branches have their
ordinary meanings. Transferring an accepting exit adds one external write.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveStageLink

open BurstRAM BurstRAM.PrivateRAM

variable {d r k w : ℕ} {pcs : Fin d → ℕ}
variable (T : (s : Fin d) → Template (pcs s) r k) (next : Fin d → Option (Fin d))
variable (pub : Fin k → Word w) (addr : Word w)

@[simp] theorem withExtras_tmp (small : Fin r → Word w) (a t v : Word w) :
    withExtras small a t v (tmpReg r) = v := by
  change Fin.append small (extraRegs a t v) (Fin.natAdd r (2 : Fin 3)) = v
  simp [extraRegs]

end LiveStageLink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded incidence lists in the descriptor scans

The third scan of Appendix E appends old-position and role identifiers to bounded lists at
their new owners. In the first scan the same operation records members of each wire bundle.
The arrays store the count and the contiguous identifier slots separately. The code below
executes one insertion in the burst RAM. Its three external probes and seven instructions
are independent of the payload width described by the identifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

/-- The caller supplies the count-cell address, the first row address, the slot capacity and
the identifier in registers 0–3. Registers 4–6 hold the count, slot address and unit. -/
def appendRecord {k : ℕ} : List (Op 7 k) :=
  [.read 4 0, .guardLt 4 2, .binary .add 5 1 4, .write 5 3,
    .constant 6 1, .binary .add 4 4 6, .write 0 4]

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveHeaderBoundedRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Completing a bounded native stage

The active calls preserve all source choices and memory effects. A single
extra empty choice list acknowledges the end cursor and produces the
accepting report seen by the linker.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveHeaderBounded

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w p r k : ℕ}

/-- An active worker's report with the three local cursor-bound instructions prepended. -/
def activeReport (rep : Report w) : Report w := ⟨.tick :: .tick :: .tick :: rep.events, rep.result⟩

/-- The terminal report of the bound check, accepting after its three local instructions. -/
def closedReport (w : ℕ) : Report w := ⟨[.tick,.tick,.tick], none⟩

@[simp] theorem activeReport_probes (rep : Report w) : (activeReport rep).probes = rep.probes := rfl

@[simp] theorem closedReport_probes : (closedReport w).probes = 0 := rfl

@[simp] theorem activeReport_after (m : Memory w) (rep : Report w) :
    after m (activeReport rep).events = after m rep.events := rfl

@[simp] theorem activeReport_choiceBits (rep : Report w) : choiceBits (activeReport rep).events = choiceBits rep.events := rfl

end LiveHeaderBounded

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed dispatcher for the compressor descriptor passes

The controller occupies tag zero. A worker has a finite native table and
its own public parameter format. On each worker call the active frame
supplies an exclusive cursor bound followed by the parameters. At the
bound the stage linker writes tag zero and returns to the controller. Thus
level counts and pass repetitions change memory and cursors while the
dispatcher table is fixed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

/-- An indexed family of native passes. The dispatcher assigns the pass at index `i` to tag `i
+ 1` and reserves tag zero for the controller. -/
abbrev Catalog (d : ℕ) := Fin d → Pass

end CompressorRecords.Schedule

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

/-- All levels use the initial position count as their rectangular capacity. -/
structure Layout where
  /-- Fixed dimensions of the directory, level headers, incidence columns, and slot records. -/
  shape : Shape
  /-- Starting address of the controller workspace that precedes the active frame and
  directory. -/
  base : ℕ
  /-- Initial position count used as the common rectangular capacity across levels. -/
  positions : ℕ
  /-- Number of persistent level regions allocated after the directory. -/
  levels : ℕ

variable (L : Layout)

/-- Starting address of the active frame, nine words past the controller workspace base. -/
def frameBase := L.base + 9
/-- Address reserved immediately after the active frame and immediately before the directory. -/
def plannerTag := frameBase L + (L.shape.arity + 1)
/-- Starting address of the first scheduler directory row, just past the planner tag cell. -/
def directoryBase := plannerTag L + 1
/-- Number of directory rows per level, combining whole-level passes and site passes for every
position. -/
def passesPerLevel := L.shape.levelPasses + L.shape.sitePasses * L.positions
/-- Total directory row count for initialization and all allocated levels. -/
def directoryRows := L.shape.initialRows + L.levels * passesPerLevel L
/-- Address of the first level header, after all fixed-width directory rows. -/
def levelsBase := directoryBase L + directoryRows L * (L.shape.arity + 3)
/-- Size in words of the scalar header, six incidence pointers, and one pointer per table. -/
def levelHeaderWords := L.shape.scalarFields + 6 + L.shape.tables
/-- Number of slots available in a full level, obtained by multiplying positions by slots per
position. -/
def slotCapacity := L.positions * L.shape.slots
/-- Size in words of one rectangular table containing a fixed-width record for every reserved
slot. -/
def tableWords := slotCapacity L * L.shape.fields
/-- Word stride between successive levels, including the header, all incidence columns, and all
tables. -/
def levelWords := levelHeaderWords L + 6 * slotCapacity L + L.shape.tables * tableWords L
/-- Address of the header at the given zero-based level index. -/
def levelStart (level : ℕ) := levelsBase L + level * levelWords L
/-- First address beyond the final allocated level. -/
def endAddress := levelStart L L.levels

/-- Address of the first incidence column immediately after this level's header. -/
def incidenceStart (level : ℕ) := levelStart L level + levelHeaderWords L

/-- Starting address of the rectangular tables after the six incidence columns of this level. -/
def arrayBase (level : ℕ) := incidenceStart L level + 6 * slotCapacity L

end CompressorRecords.DescriptorSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning the placement array into local preimage lists

In the third scan of Appendix E, the selected layout has assigned each old site to one
new owner. Visit the old sites in index order. One fixed RAM call reads the selected
owner, appends the old site's index to that owner's bounded list, and returns the next
old index in the persistent state. The call rejects a malformed owner or an exhausted
row. The local traversal of §13 then has all immediate preimages in directly addressed
order, even when the same old vertex supplied several distinct motif roles.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

/-- Public words give the old-site count, owner-array base, new-site count, count-array
base, row width, and row-array base. Register 3 is the old-site index. -/
def prepareRow : List (Op 7 6) :=
  [.stateWord 3, .publicWord 4 0, .guardLt 3 4, .publicWord 4 1,
    .binary .add 4 4 3, .read 5 4, .publicWord 4 2, .guardLt 5 4,
    .publicWord 0 3, .binary .add 0 0 5, .publicWord 2 4,
    .binary .mul 5 5 2, .publicWord 1 5, .binary .add 1 1 5]

/-- One call per old index. Register 6 is the unit loaded by the append operation. -/
def collectPreimage : List (Op 7 6) :=
  prepareRow ++ appendRecord ++ [.binary .add 3 3 6]

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotRegularization
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regularizing labeled wire slots

In Section 7.2 and Appendix C of *VP and VNP differ over every field*,
surviving role edges carry an identifier for their motif, role pair and
subdivision number. Once their two base-endpoint fibers have a common size,
the fibers can be numbered separately. Parallel dummy edges fill any
deficit. All numbering is at the base, so it transports along the remaining
lane without depending on widths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {B E L : Type*} {k d : ℕ}

/-- A common deficit in the two endpoint counts can be padded to degree
`d`. Real slots keep their ID order inside each fiber and dummy slots follow
them. The next-base permutation may be the cyclic shift on the tag. -/
def paddedSlotIndexing [Fintype E] [LinearOrder E] [DecidableEq B] [Zero L]
    (src dst : E → B) (shift : E → L) (hends : ∀ e, dst e ≠ src e)
    (hsrc : ∀ b, Fintype.card {e // src e = b} = k)
    (hdst : ∀ b, Fintype.card {e // dst e = b} = k)
    (hkd : k ≤ d) (next : Equiv.Perm B) (hnext : ∀ b, next b ≠ b) :
    SlotIndexing B (PaddedId B E (d - k)) L d (paddedSource src) (paddedTarget dst next)
      (paddedShift shift) := by
  let combine : (B × Fin k ⊕ B × Fin (d - k)) ≃ B × Fin d :=
    (Equiv.prodSumDistrib B (Fin k) (Fin (d - k))).symm.trans
      ((Equiv.refl B).prodCongr (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkd))))
  let out := (Equiv.sumCongr (numberFiber src hsrc) (Equiv.refl (B × Fin (d - k)))).trans combine
  let inc := (Equiv.sumCongr (numberFiber dst hdst)
    (next.prodCongr (Equiv.refl (Fin (d - k))))).trans combine
  have source (e : PaddedId B E (d - k)) : (out e).1 = paddedSource src e := by
    cases e <;> rfl
  have target (e : PaddedId B E (d - k)) : (inc e).1 = paddedTarget dst next e := by
    cases e <;> rfl
  let G : SlotGraph B d := {
    target := out.symm.trans inc
    ends_ne := by
      intro p
      obtain ⟨e, rfl⟩ := out.surjective p
      change (inc (out.symm (out e))).1 ≠ (out e).1
      rw [out.symm_apply_apply, source, target]
      cases e with
      | inl e => exact hends e
      | inr p => exact hnext p.1 }
  exact {
    graph := ⟨G, fun p ↦ paddedShift shift (out.symm p)⟩
    outgoing := out
    incoming := inc
    src_eq := source
    dst_eq := target
    match_eq e := congrArg inc (out.symm_apply_apply e)
    displacement_eq e := congrArg (paddedShift shift) (out.symm_apply_apply e) }

theorem cycleTags_ne {V Tag : Type*} {J : ℕ} (index : Tag ≃ Fin J) (hJ : 1 < J)
    (b : V × Tag) : cycleTags index b ≠ b := by
  intro h
  have hrot := congrArg (fun p : V × Tag ↦ index p.2) h
  change index (index.symm (finRotate J (index b.2))) = index b.2 at hrot
  rw [index.apply_symm_apply] at hrot
  cases J with
  | zero => omega
  | succ n =>
    have he := congrArg Fin.val hrot
    rw [coe_finRotate] at he
    split at he
    · rename_i hlast
      rw [hlast] at he
      simp at he
      omega
    · omega

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SurvivingSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

namespace Compression.SurvivingSlots

theorem sourceRole_ne_targetRole (layout : Bool) (e : Fin 4) :
    sourceRole layout e ≠ targetRole layout e :=
  (by decide : ∀ l : Bool, ∀ t : Fin 4, sourceRole l t ≠ targetRole l t) layout e

variable {R M V T : Type*}

/-- Counting the incidences at a vertex can be done separately for each type,
then independently for the motif and the subdivision index. -/
def endpointFiberEquiv (role : R → M → V) (pick : T → R) (subdiv : T → ℕ) (v : V) :
    {i : Id M subdiv // endpoint role pick i = v} ≃
      Σ t, {m : M // role (pick t) m = v} × Fin (subdiv t) where
  toFun i := ⟨i.1.1, ⟨i.1.2.1, i.2⟩, i.1.2.2⟩
  invFun i := ⟨⟨i.1, i.2.1.1, i.2.2⟩, i.2.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The uniform degree formula applies to either orientation. Here `r` is
the common number of occurrences of each role at any site. -/
theorem card_endpoint [Fintype M] [Fintype T] [DecidableEq V]
    (role : R → M → V) (pick : T → R) (subdiv : T → ℕ) {r : ℕ}
    (hrole : ∀ k v, Fintype.card {m : M // role k m = v} = r) (v : V) :
    Fintype.card {i : Id M subdiv // endpoint role pick i = v} = r * ∑ t, subdiv t := by
  rw [Fintype.card_congr (endpointFiberEquiv role pick subdiv v)]
  simp [Fintype.card_prod, hrole, Finset.mul_sum]

/-- Distinct roles give distinct endpoints, including after projection to the
base when the three projected roles are pairwise distinct. -/
theorem endpoint_ne (role : R → M → V) (src dst : T → R)
    (hrole : ∀ m, Function.Injective (fun k ↦ role k m))
    (hdiff : ∀ t, src t ≠ dst t) {subdiv : T → ℕ} (i : Id M subdiv) :
    endpoint role src i ≠ endpoint role dst i :=
  fun h ↦ hdiff i.1 (hrole i.2.1 h)

/-- The three pairwise inequalities of Appendix C imply role injectivity. -/
theorem injective_roleMap (A B D : M → V) (m : M)
    (h : A m ≠ B m ∧ A m ≠ D m ∧ B m ≠ D m) :
    Function.Injective (fun k ↦ roleMap A B D k m) := by
  intro k l he
  cases k <;> cases l <;> simp_all [roleMap, ne_comm]

end Compression.SurvivingSlots

namespace Compression.PackingData

open SurvivingSlots

variable {V H Tag L : Type*} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- Each surviving slot has distinct packed bases for its source and target,
including parallel slots of the same supply type. -/
theorem survivingSlot_bases_ne [Module (ZMod 2) Tag]
    (hφ : P.slots.ValidTagOffsets P.tagShift P.offset)
    (layout : Bool) {subdiv : Fin 4 → ℕ} (i : Id P.Motif subdiv) :
    packedBase (endpoint (P.survivingRole layout) (sourceRole layout) i) ≠
    packedBase (endpoint (P.survivingRole layout) (targetRole layout) i) := by
  apply endpoint_ne (fun k m ↦ packedBase (P.survivingRole layout k m)) _ _ _
    (sourceRole_ne_targetRole layout)
  intro m
  have hm := injective_roleMap (packedBase ∘ P.roleA) (packedBase ∘ P.roleB)
    (packedBase ∘ P.roleD layout) m (P.distinct_roleBases hφ layout m)
  have hmap (k : PackedRole) :
      packedBase (P.survivingRole layout k m) = roleMap (packedBase ∘ P.roleA)
        (packedBase ∘ P.roleB) (packedBase ∘ P.roleD layout) k m := by
    cases k <;> rfl
  simpa only [hmap] using hm

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RegularizedMotifs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The regularized graph of a shrinking step

The graph constructed at the end of Section 7.2 of *VP and VNP differ
over every field* is a lift over the pairs consisting of an old base and a
tag. A motif in its lane-zero section supplies one base identifier for each
surviving type and subdivision. The role-to-role displacement restores the
actual lanes at its ends. The uniform role counts give the common deficit
that the cyclic dummy arcs fill.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open SurvivingSlots

variable {V H Tag L : Type*} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Each packed base has the same `dQ` role count among lane-zero motifs. -/
theorem card_roleBase (hc : 2 ≤ c) (layout : Bool) (r : PackedRole) (b : V × Tag) :
    Fintype.card {z : P.BaseMotif // P.roleBase layout r z = b} = d * (3 * (2 ^ c * d) / 4) := by
  unfold roleBase
  rw [Fintype.card_congr (P.baseRoleFiberEquiv (P.survivingRole layout r)
    (P.survivingRole_translate layout r) b 0)]
  cases r with
  | a => exact P.card_roleA hc _
  | b => exact P.card_roleB hc _
  | d => exact P.card_roleD hc layout _

variable [Module (ZMod 2) Tag]

/-- A lift of the padded, subdivided surviving graph over the packed bases.
Every genuine ID is numbered in the given order of lane-zero IDs, and the
dummy slots go to the next tag without changing the remaining lane. -/
def regularizedSlotIndexing (hc : 2 ≤ c) (hφ : P.slots.ValidTagOffsets P.tagShift P.offset)
    (layout : Bool) (subdiv : Fin 4 → ℕ) [LinearOrder (Id P.BaseMotif subdiv)]
    {d' J : ℕ} (hd : survivingDegree d c subdiv ≤ d') (tagIndex : Tag ≃ Fin J) (hJ : 1 < J) :
    SlotIndexing (V × Tag) (PaddedId (V × Tag) (Id P.BaseMotif subdiv)
      (d' - survivingDegree d c subdiv)) L d'
      (paddedSource (endpoint (P.roleBase layout) (sourceRole layout)))
      (paddedTarget (endpoint (P.roleBase layout) (targetRole layout)) (cycleTags tagIndex))
      (paddedShift (P.roleDisplacement layout (sourceRole layout) (targetRole layout))) := by
  refine paddedSlotIndexing _ _ _ ?_ ?_ ?_ hd _ (cycleTags_ne tagIndex hJ)
  · intro i
    exact (P.survivingSlot_bases_ne hφ layout
      (subdiv := subdiv) ⟨i.1, i.2.1.1, i.2.2⟩).symm
  · exact card_endpoint _ _ subdiv (P.card_roleBase hc layout)
  · exact card_endpoint _ _ subdiv (P.card_roleBase hc layout)

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkPayload
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared payloads of the shrinking step

Each surviving motif wire in §7.2 is divided into contiguous strings. Its
subdivision labels are numbered at the base by lane-zero motif IDs and then
lifted at the absolute lane of the source role. A padding slot has a unique
empty string. Thus summing shared output-slot assignments is equivalent to
summing one shared word on each original surviving motif wire.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open SurvivingSlots ShrinkPayload

variable {V H Tag L : Type*} {c d d' pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (layout : Bool) (subdiv : Fin 4 → ℕ)
variable (width : P.Motif → Fin 4 → ℕ)
variable (outgoing : PaddedId (V × Tag) (Id P.BaseMotif subdiv) pad ≃ (V × Tag) × Fin d')

/-- Numbering and zero-width padding preserve any additive charge on the
widths with zero charge on a dummy. Taking the charge to be squared width
divided by slot mass identifies the actual graph energy in (7.2). -/
theorem sum_shrinkSlotWidth [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
    {A : Type*} [AddCommMonoid A] (charge : ℕ → A) (hzero : charge 0 = 0) :
    (∑ a : ((V × Tag) × L) × Fin d',
      charge (P.shrinkSlotWidth layout subdiv width outgoing ((a.1.1,a.2),a.1.2))) =
      ∑ i : Id P.Motif subdiv, charge (splitWidth (width i.2.1 i.1) (subdiv i.1) i.2.2) := by
  classical
  let e := P.shrinkArcEquiv layout subdiv outgoing
  let f (i : Id P.Motif subdiv ⊕ ((V × Tag) × Fin pad) × L) := charge (classWidth subdiv width i)
  change (∑ a, f (e.symm a)) = _
  rw [e.symm.sum_comp f, Fintype.sum_sum_type]
  simp [f, classWidth, hzero]

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifSelector
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Synchronizing selectors on a wire motif

In Theorem 6.1 of *VP and VNP differ over every field* the same finite
selector list is carried on every supply edge. Each party checks only
its incident edges. Connectivity makes the surviving selector lists
global, with each list contributing once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector

open Relation

variable {J E S R : Type*}

open scoped Classical in
/-- Summing over all edge selectors with the local checks gives a single
sum over global selectors. The factors may vanish or cancel in the ring. -/
theorem sum_local_checks [Nonempty J] [Fintype J] [Fintype E] [Fintype S] [CommSemiring R]
    (G : Supply J E) (L : J → S → R) :
    (∑ x : E → S, ∏ j, if Agrees G x j then L j (x (G.anchor j)) else 0) =
      ∑ s : S, ∏ j, L j s := by
  classical
  let e₀ := G.anchor (Classical.choice ‹Nonempty J›)
  have hconst {s t : S} (h : (fun _ : E => s) = fun _ => t) : s = t := congrFun h e₀
  have hf (x : E → S) :
      (∏ j, if Agrees G x j then L j (x (G.anchor j)) else 0) =
        ∑ s : S, if x = (fun _ => s) then ∏ j, L j s else 0 := by
    by_cases h : ∀ j, Agrees G x j
    · obtain ⟨t, rfl⟩ := (agrees_iff_constant G x).mp h
      rw [Finset.sum_eq_single t]
      · simp [h]
      · intro s _ hs
        exact ite_eq_right (fun he => hs (hconst he).symm)
      · simp
    · obtain ⟨j, hj⟩ := not_forall.mp h
      have hleft : (∏ j, if Agrees G x j then L j (x (G.anchor j)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      rw [hleft]
      apply Eq.symm (Finset.sum_eq_zero _)
      intro s _
      exact ite_eq_right (fun he => h ((agrees_iff_constant G x).mpr ⟨s, he⟩))
  simp_rw [hf]
  rw [Finset.sum_comm]
  simp

end MotifSelector

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ExpanderSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numbering the arcs of a regular expander

The graph supplied by Theorem 5.1 has paired arcs. The wire construction
uses one outgoing and one incoming slot for each arc. At the destination
we use the outgoing number of its reverse as the incoming slot number.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {V : Type*} {d : ℕ}

/-- Use paired arcs as the outgoing and incoming slots of a directed graph. -/
def RegularArcGraph.toSlotGraph (G : RegularArcGraph V d) : Compression.SlotGraph V d :=
  ⟨G.reverse, G.ends_ne⟩

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifAdmission
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer admission tests for a fixed rational wire motif

Theorem 6.1 of *VP and VNP differ over every field* selects a demand grid
point and a block repetition count from the input widths. The outer supply
index is admitted by testing a rational quadratic bound. Clearing the fixed
mass denominators gives integer algorithms for all three operations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifAdmission

open MotifGrid

variable {I : Type*} [Fintype I]

theorem ceilRoot_le_iff (n d k : ℕ) (hd : 0 < d) :
    ceilRoot n d ≤ k ↔ n ≤ k ^ 2 * d := by
  by_cases hn : n = 0
  · simp [hn, ceilRoot]
  · rw [ceilRoot, ite_eq_right hn, floorRoot_eq, Nat.succ_le_iff, Nat.sqrt_lt',
      Nat.div_lt_iff_lt_mul hd]
    omega

/-- The integer calculation gives the ceiling used in the real width estimate. -/
theorem copies_eq (p : I → ℚ) (hp : ∀ i, 0 < p i) (b : I → ℕ) (L : ℕ) (hL : 0 < L) :
    copies p b L = MotifWidths.copies (widthNorm (realWidths p) (fun i => b i)) L := by
  apply eq_of_forall_ge_iff
  intro k
  have hn : 0 ≤ widthNorm (realWidths p) (fun i => (b i : ℝ)) := Real.sqrt_nonneg _
  rw [copies, ceilRoot_le_iff _ _ _ (Nat.mul_pos (pow_pos hL _) (denominator_pos p)),
    MotifWidths.copies, Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hL),
    ← sq_le_sq₀ hn (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg L)),
    norm_sq_eq p hp b, div_le_iff₀ (Nat.cast_pos.mpr (denominator_pos p)), mul_pow, mul_assoc]
  norm_cast

/-- Every variable energy accumulator, including intermediate partial sums
of its nonnegative summands, has a fixed quadratic magnitude bound. -/
theorem energy_le (p : I → ℚ) (b : I → ℕ) (M : ℕ) (hb : ∀ i, b i ≤ M) :
    energy p b ≤ (∑ i, weight p i) * M ^ 2 := by
  rw [energy, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hb i) 2)

/-- A fixed coefficient bounds the repetition count linearly in the input width. -/
theorem copies_le (p : I → ℚ) (b : I → ℕ) (L M : ℕ) (hL : 0 < L)
    (hb : ∀ i, b i ≤ M) : copies p b L ≤ ((∑ i, weight p i) + 1) * (M + 1) := by
  let W := ∑ i, weight p i
  apply (ceilRoot_le_iff _ _ _ (Nat.mul_pos (pow_pos hL _) (denominator_pos p))).mpr
  have hW : W ≤ (W + 1) ^ 2 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  calc
    energy p b ≤ W * M ^ 2 := energy_le p b M hb
    _ ≤ (W + 1) ^ 2 * (M + 1) ^ 2 :=
      Nat.mul_le_mul hW (Nat.pow_le_pow_left (Nat.le_succ _) 2)
    _ = ((W + 1) * (M + 1)) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hL _) (denominator_pos p))

/-- The finite payload search box is linear in the original maximum width. -/
theorem payloadCap_le {J : Type*} [Fintype J] (p : I → ℚ) (q : J → ℚ)
    (b : I → ℕ) (L M : ℕ) (R : ℚ) (hL : 0 < L) (hb : ∀ i, b i ≤ M) :
    payloadCap q (copies p b L) L R ≤
      (((∑ i, weight p i) + 1) * L * R.num.natAbs * denominator q) * (M + 1) := by
  apply (Nat.mul_le_mul_right (denominator q) (Nat.mul_le_mul_right R.num.natAbs
    (Nat.mul_le_mul_right L (copies_le p b L M hL hb)))).trans_eq
  ring

end MotifAdmission

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifDemandPadding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Demand padding in a repeated wire identity

Theorem 6.1 fixes surplus bits to zero at both ends of each demand wire.
A desired index is included as the same natural number in the larger range
and read in consecutive fields of the base width. Equality at the two ends
is then equivalent to equality in every field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifDemandPadding

open WireTensor

variable {J D R : Type*} [Fintype D]

/-- Each field can be read directly from the original index by division and remainder. -/
theorem padFields_digit {b u a : ℕ} (h : b ≤ u * a) (x : Fin (2 ^ b)) (i : Fin u) :
    ((padFields h x i : Fin (2 ^ a)) : ℕ) = x.val / (2 ^ a) ^ i.val % (2 ^ a) := rfl

/-- The product of the repeated base demands on the padded input is exactly
the desired demand tensor. This is an entrywise identity over any coefficient
semiring, also for zero copies or zero widths. -/
theorem coeff_eq_prod_chunks [CommSemiring R] (src dst : D → J) {b a : D → ℕ} {u : ℕ}
    (hab : ∀ e, b e ≤ u * a e) (x : ∀ j, HalfBits src dst b j) :
    (wireNetwork (k := R) src dst (fun e ↦ Fin (2 ^ b e))).coeff x =
      ∏ i : Fin u, (wireNetwork (k := R) src dst (fun e ↦ Fin (2 ^ a e))).coeff
        (fun j ↦ demandChunk src dst hab i j (x j)) := by
  classical
  by_cases same : ∀ e, (x (src e)).1 e rfl = (x (dst e)).2 e rfl
  · simp [wireNetwork, demandChunk, same]
  · obtain ⟨e, he⟩ := not_forall.mp same
    have mismatch : ¬ ∀ i, padFields (hab e) ((x (src e)).1 e rfl) i =
        padFields (hab e) ((x (dst e)).2 e rfl) i :=
      fun h ↦ he ((padFields (hab e)).injective (funext h))
    obtain ⟨i, hi⟩ := not_forall.mp mismatch
    have hX : (wireNetwork (k := R) src dst (fun e ↦ Fin (2 ^ b e))).coeff x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right (fun h ↦ (he h).elim))
    have hY : (wireNetwork (k := R) src dst (fun e ↦ Fin (2 ^ a e))).coeff
        (fun j ↦ demandChunk src dst hab i j (x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right (fun h ↦ (hi h).elim))
    exact hX.trans (Finset.prod_eq_zero (Finset.mem_univ i) hY).symm

end MotifDemandPadding

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifLocalSelectors
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local selector checks inside wire tensors

The selector carried by each edge is read at its two incident parties. This
realizes the global selector sum as a contraction of one wire network, and
retains the payload on each individual edge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector

open WireTensor

variable {J E S R : Type*}

open scoped Classical in
/-- Exact local-map implementation of the selector sum in Theorem 6.1. -/
theorem applyLocal_selectedMap [Nonempty J] [Fintype J] [Fintype E] [Fintype S]
    [CommSemiring R] {I : E → Type*} [∀ e, Fintype (I e)] {C : J → Type*} (G : Supply J E)
    (L : ∀ (_ : S) (j : J), C j → Half G I j → R) :
    applyLocal (B := (wireNetwork (k := R) G.src G.dst (fun e => S × I e)).Basis)
      (selectedMap G L) (wireNetwork G.src G.dst (fun e => S × I e)).coeff =
      ∑ s, applyLocal (B := (wireNetwork (k := R) G.src G.dst I).Basis)
        (L s) (wireNetwork G.src G.dst I).coeff := by
  classical
  funext c
  rw [Finset.sum_apply]
  erw [applyLocal_wireNetwork G.src G.dst (fun e => S × I e) (selectedMap G L) c]
  have he (s : S) := applyLocal_wireNetwork G.src G.dst I (L s) c
  simp_rw [he]
  let eqv := Equiv.arrowProdEquivProdArrow E (fun _ => S) I
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [selectedMap, halfAgrees_edgeAssignment, readAnchor_edgeAssignment,
    mapHalf_edgeAssignment]
  change (∑ x : E → S, ∑ y : ∀ e, I e,
    ∏ j, if Agrees G x j then L (x (G.anchor j)) j (c j) (edgeAssignment G.src G.dst y j)
      else 0) = _
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset S))]
  exact Finset.sum_congr rfl fun y _ =>
    sum_local_checks G (fun j s => L s j (c j) (edgeAssignment G.src G.dst y j))

end MotifSelector

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifEntry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the entries of a grouped motif map

For the construction on page 21, the input at a party is a collection of
incident bit strings. Read their common selector sequence, check its full
width vector, then use each copy's demand and supply fields to look up one
parameter. The output list records multiplicities in the resulting monomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifEntry

open MotifSelector

/-- Reading the indicated demand chunk agrees with the padding injection. -/
theorem fieldIndex_eq_padFields {w u a : ℕ} (h : w ≤ u * a) (x : Fin (2 ^ w)) (i : Fin u) :
    fieldIndex (inputBits x) (a * i.val) a = MotifDemandPadding.padFields h x i := by
  apply Fin.ext
  rw [MotifDemandPadding.padFields_digit, ← pow_mul, ← readField_inputBits]
  rfl


/-- Locate one selector above the payload. -/
def readTag {u bits v : ℕ} (x : Fin (v + u * bits) → Bool) (i : Fin u) : Word bits :=
  fieldIndex x (v + bits * i.val) bits

theorem readTag_inputBits {u bits v : ℕ} (x : Word (v + u * bits)) (i : Fin u) :
    readTag (inputBits x) i = (wireFields u bits v x).1 i := by
  apply Fin.ext
  change readField (inputBits x) _ _ = x.val / 2 ^ v / (2 ^ bits) ^ i.val % 2 ^ bits
  rw [readField_inputBits, Nat.div_div_eq_div_mul, pow_add 2 v (bits * i.val), pow_mul 2 bits i.val]

theorem payloadBits_inputBits {u bits v : ℕ} (x : Word (v + u * bits)) :
    payloadBits (inputBits x) = inputBits (wireFields u bits v x).2 := by
  funext i
  change x.val.testBit i.val = (x.val % 2 ^ v).testBit i.val
  simp [Nat.testBit_mod_two_pow, i.isLt]

theorem fieldIndex_eq_unpack {u : ℕ} (w : Fin u → ℕ) (x : Word (∑ i, w i)) (i : Fin u) :
    fieldIndex (inputBits x) (offset w i) (w i) = unpackFields w x i := by
  apply Fin.ext
  change readField (inputBits x) _ _ = (x.val / ∏ j : Fin i.val,
    2 ^ w (Fin.castLE i.isLt.le j)) % (2 ^ w i)
  rw [readField_inputBits, Finset.prod_pow_eq_pow_sum]
  rfl

variable {J E S V : Type*} {C : J → Type*} {bits u : ℕ}

/-- The code table can be searched even when some bit patterns are unused. -/
def decode (table : List S) (code : S ↪ Word bits) (tag : Word bits) : Option S :=
  table.find? (fun s => decide (code s = tag))

theorem decode_eq_some (table : List S) (complete : ∀ s, s ∈ table)
    (code : S ↪ Word bits) (tag : Word bits) (s : S) :
    decode table code tag = some s ↔ code s = tag := by
  constructor
  · intro h
    simpa using List.find?_some h
  · intro hs
    cases h : decode table code tag with
    | none =>
      have hn := List.find?_eq_none.mp h s (complete s)
      simp [hs] at hn
    | some t =>
      have ht : code t = tag := by simpa using List.find?_some h
      rw [code.injective (ht.trans hs.symm)]

/-- Read the reference half-wire without using choice. -/
def anchor [DecidableEq J] (G : Supply J E) {I : E → Type*} (j : J) (x : Half G I j) :
    I (G.anchor j) :=
  if h : j = G.src (G.anchor j) then x.1 _ h else
    x.2 _ ((G.anchor_incident j).resolve_left fun he => h he.symm).symm

theorem anchor_eq_readAnchor [DecidableEq J] (G : Supply J E) {I : E → Type*}
    (j : J) (x : Half G I j) : anchor G j x = readAnchor G j x := by
  unfold anchor readAnchor
  split <;> simp_all

variable [DecidableEq J] [Fintype E]

/-- Check a party's source and target ports, testing one copy at a time. -/
def consistent (G : Supply J E) (j : J) (tags : Half G (fun _ => Fin u → Word bits) j) :
    Bool :=
  let t := anchor G j tags
  decide (∀ e, (if h : j = G.src e then ∀ i, tags.1 e h i = t i else True) ∧
    (if h : j = G.dst e then ∀ i, tags.2 e h i = t i else True))

theorem consistent_iff {I : E → Type*} (G : Supply J E) (j : J)
    (fields : Half G (fun e => (Fin u → Word bits) × I e) j) :
    consistent G j (mapHalf G (fun _ => Prod.fst) fields) = true ↔ HalfAgrees G j fields := by
  have ha : anchor G j (mapHalf G (fun _ => Prod.fst) fields) = (readAnchor G j fields).1 := by
    rw [← anchor_eq_readAnchor]
    unfold anchor
    split <;> rfl
  unfold consistent
  dsimp only
  rw [decide_eq_true_iff, ha]
  unfold HalfAgrees
  constructor
  · intro h
    constructor
    · intro e he
      exact funext (by simpa [he, mapHalf] using (h e).1)
    · intro e he
      exact funext (by simpa [he, mapHalf] using (h e).2)
  · rintro ⟨hl, hr⟩ e
    constructor
    · split <;> rename_i he
      · exact fun i => congrFun (hl e he) i
      · trivial
    · split <;> rename_i he
      · exact fun i => congrFun (hr e he) i
      · trivial

/-- Decode the anchor sequence, checking each tag against the fixed selector
table. Once decoded, the array can be indexed when computing payload offsets. -/
def selectors? (table : List S) (code : S ↪ Word bits) (tags : Fin u → Word bits) :
    Option (Fin u → S) :=
  let a := Vector.ofFn (fun i => decode table code (tags i))
  if h : ∀ i : Fin u, (a[i.val]).isSome then
    some (fun i => (a[i.val]).get (h i)) else none

theorem selectors_spec (table : List S) (complete : ∀ s, s ∈ table)
    (code : S ↪ Word bits) (tags : Fin u → Word bits) (θ : Fin u → S) :
    selectors? table code tags = some θ ↔ sequenceCode code u θ = tags := by
  simp only [selectors?, Vector.getElem_ofFn]
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact funext fun i => (decode_eq_some table complete code _ _).1 (Option.some_get (h i)).symm
    · intro he
      exact funext fun i => Option.get_of_eq_some _ ((decode_eq_some table complete code _ _).2
        (congrFun he i))
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun he => h fun i => Option.isSome_iff_exists.mpr
      ⟨θ i, (decode_eq_some table complete code _ _).2 (congrFun he i)⟩

/-- Read the local supply fields in copy order and check the total vector on
all edges. The last test also checks coordinates away from the current party. -/
def extract (G : Supply J E) (w : S → E → ℕ) (v : E → ℕ) (θ : Fin u → S)
    (j : J) (c : Fin u → C j) (x : Half G (fun e => Fin (v e) → Bool) j) :
    Option (EntryIndices G C w u j) :=
  if ∀ e, v e = totalWidth w θ e then
    some (fun i => ⟨θ i, c i, mapHalf G (fun e y =>
      fieldIndex y (offset (fun l => w (θ l) e) i) (w (θ i) e)) x⟩)
  else none

omit [DecidableEq J] in
theorem extract_inputBits (G : Supply J E) (w : S → E → ℕ) (v : E → ℕ)
    (θ : Fin u → S) (j : J) (c : Fin u → C j) (x : Half G (fun e => Word (v e)) j) :
    extract G w v θ j c (mapHalf G (fun _ => inputBits) x) = payloadIndices G w v θ j c x := by
  unfold extract payloadIndices
  by_cases h : v = totalWidth w θ
  · subst v
    rw [ite_eq_left (fun _ => rfl), dite_eq_left rfl]
    apply congrArg some
    funext i
    congr 2
    apply Prod.ext
    · funext e he
      exact fieldIndex_eq_unpack _ _ i
    · funext e he
      exact fieldIndex_eq_unpack _ _ i
  · rw [ite_eq_right (fun he => h (funext he)), dite_eq_right h]

/-- Execute all the entry checks on bit-string inputs. The argument `c`
supplies the demand coordinate of each copy. -/
def indices (G : Supply J E) (w : S → E → ℕ) (table : List S) (code : S ↪ Word bits)
    (v : E → ℕ) (j : J) (c : Fin u → C j)
    (x : Half G (fun e => Fin (v e + u * bits) → Bool) j) : Option (EntryIndices G C w u j) :=
  let tags := mapHalf G (fun _ => readTag) x
  if consistent G j tags then
    (selectors? table code (anchor G j tags)).bind fun θ =>
      extract G w v θ j c (mapHalf G (fun _ => payloadBits) x)
  else none

/-- Correctness of the executable local parser against the grouped wire map. -/
theorem indices_eq_groupedIndices (G : Supply J E) (w : S → E → ℕ) (table : List S)
    (complete : ∀ s, s ∈ table) (code : S ↪ Word bits) (v : E → ℕ) (j : J)
    (c : Fin u → C j) (x : Half G (fun e => Word (v e + u * bits)) j) :
    indices G w table code v j c (mapHalf G (fun _ => inputBits) x) =
      groupedIndices G w code v j c x := by
  classical
  let fields := mapHalf G (fun e => wireFields u bits (v e)) x
  let tags := mapHalf G (fun _ => Prod.fst) fields
  let payload := mapHalf G (fun _ => Prod.snd) fields
  let t := (readAnchor G j fields).1
  have ht : mapHalf G (fun _ => readTag) (mapHalf G (fun _ => inputBits) x) = tags := by
    apply Prod.ext <;> funext e he i <;> exact readTag_inputBits _ i
  have hp : mapHalf G (fun _ => payloadBits) (mapHalf G (fun _ => inputBits) x) =
      mapHalf G (fun _ => inputBits) payload := by
    apply Prod.ext <;> funext e he <;> exact payloadBits_inputBits _
  have ha : anchor G j tags = t := by
    dsimp only [t]
    rw [← anchor_eq_readAnchor]
    unfold anchor
    split <;> rfl
  unfold indices groupedIndices
  dsimp only
  rw [ht, hp, ha]
  change (if consistent G j tags then _ else _) =
    (if HalfAgrees G j fields then tagIndices G w code v t j c payload else _)
  by_cases hag : HalfAgrees G j fields
  · rw [ite_eq_left hag, ite_eq_left ((consistent_iff G j fields).2 hag)]
    unfold tagIndices
    split
    · rename_i hr
      rw [(selectors_spec table complete code t hr.choose).2 hr.choose_spec]
      exact extract_inputBits _ _ _ _ _ _ _
    · rename_i hr
      cases hx : selectors? table code t with
      | none => rfl
      | some θ => exact (hr ⟨θ, (selectors_spec table complete code t θ).1 hx⟩).elim
  · rw [ite_eq_right hag, ite_eq_right (fun h => hag ((consistent_iff G j fields).1 h))]

/-- Replace the indices by their fixed parameter-table names. Repeated names
are retained once per occurrence. -/
def labels {G : Supply J E} {w : S → E → ℕ}
    (lookup : ∀ s j, C j → Half G (fun e => Word (w s e)) j → V) (j : J)
    (out : Option (EntryIndices G C w u j)) : Option (List V) :=
  out.map fun t => List.ofFn fun i => lookup (t i).1 j (t i).2.1 (t i).2.2

/-- Read a copy's fixed-size fields on the demand side, supplying zero bits
above the width of the desired demand. -/
def demandFields {D : Type*} (src dst : D → J) (a : D → ℕ) {b : D → ℕ}
    (i : Fin u) (j : J) (d : DemandBits src dst b j) : MotifDemandPadding.HalfBits src dst a j :=
  (fun e h => fieldIndex (d.1 e h) (a e * i.val) (a e),
   fun e h => fieldIndex (d.2 e h) (a e * i.val) (a e))

/-- Canonical bit strings for the two demand endpoints. -/
def demandBits {D : Type*} (src dst : D → J) {b : D → ℕ} (j : J)
    (d : MotifDemandPadding.HalfBits src dst b j) : DemandBits src dst b j :=
  (fun e h => inputBits (d.1 e h), fun e h => inputBits (d.2 e h))

omit [DecidableEq J] [Fintype E] in
theorem demandFields_eq {D : Type*} (src dst : D → J) {a b : D → ℕ}
    (hab : ∀ e, b e ≤ u * a e) (i : Fin u) (j : J)
    (d : MotifDemandPadding.HalfBits src dst b j) :
    demandFields src dst a i j (demandBits src dst j d) =
      MotifDemandPadding.demandChunk src dst hab i j d := by
  apply Prod.ext <;> funext e he <;> exact fieldIndex_eq_padFields (hab e) _ i

/-- The entry algorithm for an entire local map, including demand padding.
A failed check returns `none`; success returns the ordered parameter names. -/
def describe {D : Type*} (src dst : D → J) (a b : D → ℕ) (G : Supply J E) (w : S → E → ℕ)
    (lookup : ∀ s j, MotifDemandPadding.HalfBits src dst a j →
      Half G (fun e => Word (w s e)) j → V) (table : List S) (code : S ↪ Word bits) (v : E → ℕ)
    (j : J) (d : DemandBits src dst b j) (x : Half G (fun e => Fin (v e + u * bits) → Bool) j) :
    Option (List V) :=
  labels lookup j (indices G w table code v j (fun i => demandFields src dst a i j d) x)

section Work

/-- A metered, typed field read. The counter uses indexed bit probes and
word operations on positions, loop counters, and fixed-width base fields. -/
def meteredIndex {n : ℕ} (x : Fin n → Bool) (off k : ℕ) : Word k × ℕ :=
  let t := meteredField x off k
  (⟨t.1, by rw [show t.1 = readField x off k from congrArg Prod.fst (meteredField_spec x off k)]
            exact readField_lt _ _ _⟩, t.2)

theorem meteredIndex_spec {n : ℕ} (x : Fin n → Bool) (off k : ℕ) :
    meteredIndex x off k = (fieldIndex x off k, 6*k+1) := by
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst (meteredField_spec _ _ _))
  · change (meteredField x off k).2 = 6*k+1
    rw [meteredField_spec]

/-- Stage one stores the selector words on all local ports, checks their
agreement, and decodes the anchor's words into a random-access array. -/
def selectorRun (G : Supply J E) (table : List S) (code : S ↪ Word bits)
    (v : E → ℕ) (j : J) (x : Half G (fun e => Fin (v e + u * bits) → Bool) j) :
    Option (Fin u → S) × ℕ :=
  let batches := arrayRun fun i : Fin u => portRun G.src G.dst j (fun e y =>
    let t := meteredIndex y (v e + bits*i.val) bits
    (t.1, t.2+2)) x
  let ports : Half G (fun _ => Fin u → Word bits) j :=
    (fun e he i => (batches.1 i).1 e he, fun e he i => (batches.1 i).2 e he)
  let t := anchor G j ports
  let a := arrayRun fun i =>
    let tag := t i
    tableLookup (fun s => decide (code s = tag)) table
  let decoded := if h : ∀ i : Fin u, (a.1 i).isSome then some fun i => (a.1 i).get (h i) else none
  (if consistent G j ports then decoded else none,
    batches.2 + 2*Fintype.card E*(3*u+3) + a.2 + 3*u+2)

theorem selectorRun_value (G : Supply J E) (table : List S) (code : S ↪ Word bits)
    (v : E → ℕ) (j : J) (x : Half G (fun e => Fin (v e + u * bits) → Bool) j) :
    (selectorRun G table code v j x).1 =
      let tags := mapHalf G (fun _ => readTag) x
      if consistent G j tags then selectors? table code (anchor G j tags) else none := by
  simp only [selectorRun, portRun, arrayRun_spec, meteredIndex_spec, mapHalf,
    (tableLookup_spec _ _).1, selectors?, decode, Vector.getElem_ofFn]
  rfl

omit [DecidableEq J] in
theorem totalRun_spec (w : S → E → ℕ) (v : E → ℕ) (θ : Fin u → S) :
    totalRun w v θ = (decide (∀ e, v e = totalWidth w θ e), Fintype.card E*(3*u+4)) := by
  simp [totalRun, widthPrefix_spec, totalWidth]
  rfl

/-- Once the selector array is known, collect both sets of incident fields
for one base copy and return the corresponding parameter-table entry. -/
def nameRun {D : Type*} [Fintype D] (src dst : D → J) (a b : D → ℕ)
    (G : Supply J E) (w : S → E → ℕ) (θ : Fin u → S) (i : Fin u)
    (lookup : ∀ s j, MotifDemandPadding.HalfBits src dst a j →
      Half G (fun e => Word (w s e)) j → V) (v : E → ℕ) (j : J)
    (d : DemandBits src dst b j) (x : Half G (fun e => Fin (v e + u * bits) → Bool) j) : V × ℕ :=
  let ds := portRun src dst j (fun e y => meteredIndex y (a e * i.val) (a e)) d
  let ps := portRun G.src G.dst j (fun e y =>
    let off := widthPrefix (fun t : Fin i.val => w (θ (Fin.castLE i.isLt.le t)) e)
    let field := meteredIndex (payloadBits y) off.1 (w (θ i) e)
    (field.1, off.2 + field.2 + 2)) x
  (lookup (θ i) j ds.1 ps.1, ds.2 + ps.2 + 3)

theorem nameRun_value {D : Type*} [Fintype D] (src dst : D → J) (a b : D → ℕ)
    (G : Supply J E) (w : S → E → ℕ) (θ : Fin u → S) (i : Fin u)
    (lookup : ∀ s j, MotifDemandPadding.HalfBits src dst a j →
      Half G (fun e => Word (w s e)) j → V) (v : E → ℕ) (j : J)
    (d : DemandBits src dst b j) (x : Half G (fun e => Fin (v e + u * bits) → Bool) j) :
    (nameRun src dst a b G w θ i lookup v j d x).1 =
      lookup (θ i) j (demandFields src dst a i j d)
        (mapHalf G (fun e y => fieldIndex (payloadBits y) (offset (fun l => w (θ l) e) i)
          (w (θ i) e)) x) := by
  simp only [nameRun, portRun, meteredIndex_spec, widthPrefix_spec, demandFields, mapHalf, offset]

/-- Run the three stages on any input, including malformed selectors.
The operation count includes the parameter lookup and each output-list cons. -/
def run {D : Type*} [Fintype D] (src dst : D → J) (a b : D → ℕ)
    (G : Supply J E) (w : S → E → ℕ)
    (lookup : ∀ s j, MotifDemandPadding.HalfBits src dst a j →
      Half G (fun e => Word (w s e)) j → V) (table : List S) (code : S ↪ Word bits)
    (v : E → ℕ) (j : J) (d : DemandBits src dst b j)
    (x : Half G (fun e => Fin (v e + u * bits) → Bool) j) : Option (List V) × ℕ :=
  let sel := selectorRun G table code v j x
  match sel.1 with
  | none => (none, sel.2+1)
  | some θ =>
    let total := totalRun w v θ
    if total.1 then
      let out := scanCopies (fun i => nameRun src dst a b G w θ i lookup v j d x)
      (some out.1, sel.2+total.2+out.2+2)
    else (none, sel.2+total.2+2)

theorem run_value {D : Type*} [Fintype D] (src dst : D → J) (a b : D → ℕ)
    (G : Supply J E) (w : S → E → ℕ)
    (lookup : ∀ s j, MotifDemandPadding.HalfBits src dst a j →
      Half G (fun e => Word (w s e)) j → V) (table : List S) (code : S ↪ Word bits)
    (v : E → ℕ) (j : J) (d : DemandBits src dst b j)
    (x : Half G (fun e => Fin (v e + u * bits) → Bool) j) :
    (run src dst a b G w lookup table code v j d x).1 =
      describe src dst a b G w lookup table code v j d x := by
  unfold run describe labels indices
  dsimp only
  rw [selectorRun_value]
  let tags := mapHalf G (fun _ => readTag) x
  by_cases hag : consistent G j tags = true
  · simp only [tags] at hag
    simp only [hag, ite_true, if_true]
    cases selectors? table code _ with
    | none => rfl
    | some θ =>
      dsimp only
      rw [totalRun_spec]
      simp only [decide_eq_true_eq, Option.bind_some, extract]
      split
      · simp only [Option.map_some, (scanCopies_spec _).1, nameRun_value, mapHalf]
      · rfl
  · simp only [tags] at hag
    simp [hag]

end Work

end MotifEntry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifPowerExpansion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The repeated motif identity as an ordinary sum over total widths

After copying a fixed base identity, choices of its summands form selector
lists. The supply edge payloads are grouped by their total width vector.
The selector and validity checks in the local maps count each admissible
list exactly once, as required by Theorem 6.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector

open WireTensor

variable {J E S R : Type*} [Fintype J] [Nonempty J] [Fintype E] [Fintype S] [CommSemiring R]
variable {C : J → Type*} (G : Supply J E) (w : S → E → ℕ)
variable (L : ∀ s j, C j → Half G (fun e => Word (w s e)) j → R)
variable {u bits : ℕ} (code : S ↪ Word bits)

open scoped Classical in
theorem sum_grouped_fields (v : E → ℕ) (c : ∀ j, Fin u → C j) :
    (∑ x : ∀ e, Word (v e + u * bits),
      ∏ j, groupedMap G w L code v j (c j) (edgeAssignment G.src G.dst x j)) =
      ∑ θ : Fin u → S, ∑ y : ∀ e, Word (v e),
        ∏ j, evalIndices L j (payloadIndices G w v θ j (c j) (edgeAssignment G.src G.dst y j)) := by
  classical
  let F (t : Fin u → Word bits) (j : J) (d : Fin u → C j) (y : Half G (fun e => Word (v e)) j) :=
    evalIndices L j (tagIndices G w code v t j d y)
  let eqv := Equiv.piCongrRight (fun e => wireFields u bits (v e))
  have eqterm (z : ∀ e, (Fin u → Word bits) × Word (v e)) (j : J) :
      groupedMap G w L code v j (c j) (edgeAssignment G.src G.dst (eqv.symm z) j) =
        selectedMap G F j (c j) (edgeAssignment G.src G.dst z j) := by
    have he : (fun e => wireFields u bits (v e) (eqv.symm z e)) = z := eqv.apply_symm_apply z
    simp only [groupedMap, groupedIndices, mapHalf_edgeAssignment, he, selectedMap]
    split <;> rfl
  rw [← eqv.symm.sum_comp,
    Fintype.sum_congr _ _ (fun z => Finset.prod_congr rfl (fun j _ => eqterm z j))]
  have h := congrFun (applyLocal_selectedMap G F) c
  rw [Finset.sum_apply] at h
  erw [applyLocal_wireNetwork G.src G.dst _ (selectedMap G F) c] at h
  have he (t : Fin u → Word bits) := applyLocal_wireNetwork G.src G.dst _ (F t) c
  simp_rw [he] at h
  exact h.trans (sum_decoded_tags G w L code v c)

open scoped Classical in
/-- Each compressed term counts precisely the lists with its total width vector. -/
theorem groupedMap_contraction (v : E → ℕ) (c : ∀ j, Fin u → C j) :
    applyLocal (B := (wireNetwork (k := R) G.src G.dst (fun e => Word (v e + u*bits))).Basis)
      (groupedMap G w L code v) (wireNetwork G.src G.dst (fun e => Word (v e + u*bits))).coeff c =
      ∑ θ : Fin u → S, if v = totalWidth w θ then
        ∏ i, baseTerm G w L (θ i) (fun j => c j i) else 0 := by
  classical
  erw [applyLocal_wireNetwork G.src G.dst _ (groupedMap G w L code v) c]
  rw [sum_grouped_fields G w L code v c]
  exact Finset.sum_congr rfl fun θ _ => sum_payload_indices G w L v θ c

open scoped Classical in
/-- The repeated ordinary sum, grouped by admitted total payload widths.
Every successful selector list has exactly one outer index. -/
theorem power_expansion (admitted : Finset (E → ℕ))
    (cover : ∀ θ : Fin u → S, totalWidth w θ ∈ admitted)
    (c : ∀ j, Fin u → C j) :
    (∏ i, ∑ s, baseTerm G w L s (fun j => c j i)) =
      ∑ v ∈ admitted, applyLocal
        (B := (wireNetwork (k := R) G.src G.dst (fun e => Word (v e + u*bits))).Basis)
        (groupedMap G w L code v)
        (wireNetwork G.src G.dst (fun e => Word (v e + u*bits))).coeff c := by
  classical
  simp_rw [groupedMap_contraction G w L code _ c]
  rw [Fintype.prod_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun θ _ => by simp [cover θ]

end MotifSelector

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifConversion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conversion of a fixed wire motif

Theorem 6.1 of *VP and VNP differ over every field* converts the spectral
inequality (6.1) into ordinary tensor identities. All scalar parameters and
their integer equations are chosen before the input widths. A local matrix
entry is represented independently of the coefficient ring by either failure
or the list of parameter indices whose product is the entry.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifConversion

open WireTensor MotifGrid MotifBlocks MotifSelector MotifDemandPadding

universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J]
variable {D S : Type} [Fintype D] [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

theorem repetitions_eq (hp : ∀ i, 0 < p i) (w : D → ℕ) :
    repetitions B w = B.repetitions w := MotifAdmission.copies_eq _ hp w _ B.scale_pos

theorem energy_le (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (w : D → ℕ)
    (v : S → ℕ) (hv : v ∈ outerIndices B w) :
    widthNorm (realWidths q) (fun e => (supplyWidths B w v e : ℝ)) ^ 2 ≤
      H' * widthNorm (realWidths p) (fun e => (w e : ℝ)) ^ 2 + B.energyConstant := by
  rw [mem_outerIndices_iff B hq, MotifAdmission.admit_eq_true_iff q hq _ _ _ _ B.radius_pos.le,
    repetitions_eq B hp] at hv
  unfold supplyWidths
  rw [repetitions_eq B hp]
  exact B.padded_energy_le w v hv

theorem demand_le (hp : ∀ i, 0 < p i) (w : D → ℕ) (i : D) :
    w i ≤ repetitions B w * baseDemand B (demandGrid B hp w) i := by
  let z := demandGrid B hp w
  have hz := (MotifAdmission.selectGrid_spec p hp w (selectGrid_eq B hp w)).2
  rw [repetitions_eq B hp]
  apply MotifWidths.copies_dominate (realWidths p) w _ B.scale_pos (realWidths z.val)
    (fun j => Rat.cast_nonneg.mpr (hz j).1) (fun j => (hz j).2) _ i
  intro j
  simp [baseDemand, FixedBlock.scale, realWidths, mul_assoc, z]

/-- A local entry description before substituting any scalar parameters. -/
noncomputable def entry (hp : ∀ i, 0 < p i) (w : D → ℕ) (v : S → ℕ) (j : J)
    (x : HalfBits a b w j) (y : Half P (fun e => Word (supplyWidths B w v e)) j) :
    Option (Fin (repetitions B w) → (parameterData B).Entry) :=
  (groupedIndices P (basePayload B) (selectorCode B) v j
    (fun i => demandChunk a b (demand_le B hp w) i j x) y).map
    (fun t i => ⟨demandGrid B hp w, (t i).1, j, (t i).2.1, (t i).2.2⟩)

theorem evalEntry_grouped {A : Type*} [CommRing A] (κ : (parameterData B).Entry → A)
    (hp : ∀ i, 0 < p i) (w : D → ℕ) (v : S → ℕ) (j : J)
    (x : HalfBits a b w j) (y : Half P (fun e => Word (supplyWidths B w v e)) j) :
    evalEntry κ (entry B hp w v j x y) =
      groupedMap P (basePayload B) ((parameterData B).localMap κ (demandGrid B hp w))
        (selectorCode B) v j (fun i => demandChunk a b (demand_le B hp w) i j x) y := by
  let z := demandGrid B hp w
  have aux (o : Option (EntryIndices P (HalfBits a b (baseDemand B z)) (basePayload B)
      (repetitions B w) j)) :
      evalEntry κ (o.map (fun t i => ⟨z, (t i).1, j, (t i).2.1, (t i).2.2⟩)) =
      evalIndices ((parameterData B).localMap κ z) j o := by cases o <;> rfl
  exact aux _

/-- The ordinary sum identity in (6.2), over any commutative ring and every
assignment satisfying the fixed integral equations. -/
theorem identity [Nonempty J] {A : Type*} [CommRing A] (κ : (parameterData B).Entry → A)
    (hκ : (parameterData B).IsSolution κ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (w : D → ℕ) :
    (wireNetwork (k := A) a b (fun e => Word (w e))).coeff =
      ∑ v ∈ outerIndices B w, applyLocal
        (B := (wireNetwork (k := A) P.src P.dst (fun e => Word (supplyWidths B w v e))).Basis)
        (fun j x y => evalEntry κ (entry B hp w v j x y))
        (wireNetwork P.src P.dst (fun e => Word (supplyWidths B w v e))).coeff := by
  classical
  funext x
  erw [Finset.sum_apply]
  let z := demandGrid B hp w
  let c (j : J) (i : Fin (repetitions B w)) := demandChunk a b (demand_le B hp w) i j (x j)
  let L := (parameterData B).localMap κ z
  have base := (MotifParameters.wire_solution_iff _ _ _ _ _ _ _ _ κ).mp hκ z
  have hcopy (i : Fin (repetitions B w)) :
      (wireNetwork (k := A) a b (fun e => Word (baseDemand B z e))).coeff (fun j => c j i) =
      ∑ σ, baseTerm P (basePayload B) L σ (fun j => c j i) := by
    have h := congrFun base (fun j => c j i)
    erw [Finset.sum_apply] at h
    exact h.trans (Finset.sum_congr rfl fun σ _ =>
      applyLocal_wireNetwork (k := A) P.src P.dst (fun e => Word (basePayload B σ e))
        (C := HalfBits a b (baseDemand B z)) (L σ) (fun j => c j i))
  calc
    _ = ∏ i, (wireNetwork (k := A) a b (fun e => Word (baseDemand B z e))).coeff
        (fun j => c j i) := coeff_eq_prod_chunks a b (demand_le B hp w) x
    _ = ∏ i, ∑ σ, baseTerm P (basePayload B) L σ (fun j => c j i) :=
      Finset.prod_congr rfl fun i _ => hcopy i
    _ = _ := (power_expansion P (basePayload B) L (selectorCode B) (outerIndices B w)
      (sequence_mem_outerIndices B hq w) c).trans <| Finset.sum_congr rfl fun v _ => by
      unfold applyLocal
      apply Finset.sum_congr rfl
      intro y _
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      exact (evalEntry_grouped B κ hp w v j (x j) (y j)).symm

/-- The fixed number of outer coordinates, and the degree of every evaluated
monomial, use at most linearly many bits of wire payload per input-width unit. -/
theorem linear_index_bound (hq : ∀ i, 0 < q i) :
    ∃ C : ℕ, ∀ (M : ℕ) (w : D → ℕ), (∀ i, w i ≤ M) →
      repetitions B w ≤ C * (M + 1) ∧ ∀ v ∈ outerIndices B w, ∀ e, v e ≤ C * (M + 1) := by
  let W := (∑ i, MotifAdmission.weight p i) + 1
  let V := W * B.scale * B.radius.num.natAbs * MotifAdmission.denominator q
  refine ⟨max W V, fun M w hw => ?_⟩
  have hu := MotifAdmission.copies_le p w B.scale M B.scale_pos hw
  constructor
  · exact hu.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · intro v hv e
    have hv' := (mem_outerIndices_iff B hq w v).mp hv
    exact (MotifAdmission.payload_le_cap q hq _ _ _ _ hv' e).trans
      ((MotifAdmission.payloadCap_le p q w _ M B.radius B.scale_pos hw).trans
        (Nat.mul_le_mul_right _ (le_max_right _ _)))

/-- The fixed finite selector table used in the local entry evaluator. -/
noncomputable def selectorTable : List (Selector B) := Finset.univ.toList

/-- A base matrix entry's index in the fixed parameter vector. -/
noncomputable abbrev lookup (z : B.grid.demands) (σ : Selector B) (j : J)
    (x : HalfBits a b (baseDemand B z) j) (y : Half P (fun e => Word (basePayload B σ e)) j) :
    (parameterData B).Entry := ⟨z, σ, j, x, y⟩

/-- The bit-string evaluator specialized to this block, with fixed finite table
and code. The count records bit probes and word operations of the local scan. -/
noncomputable def runEntry [DecidableEq J] (hp : ∀ i, 0 < p i) (w : D → ℕ) (v : S → ℕ) (j : J)
    (d : MotifEntry.DemandBits a b w j)
    (x : Half P (fun e => Fin (supplyWidths B w v e) → Bool) j) :
    Option (List (parameterData B).Entry) × ℕ :=
  let z := demandGrid B hp w
  MotifEntry.run a b (baseDemand B z) w P (basePayload B) (lookup B z) (selectorTable B)
    (selectorCode B) v j d x

end MotifConversion

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshConversion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact degree refresh from a spectral expander

The expander and the field determine the finite equations of the port
motif before any old graph or widths are specified. Any solution of these
equations over a commutative ring gives the exact degree refresh (7.1).
Each block chooses an admitted payload profile from Theorem 6.1. Its
internal slots carry the profile widths together with the selector bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Refresh

open MotifGrid MotifBlocks MotifConversion SpectralGeometry NetworkKernel WireTensor DegreeRefresh

variable {k : Type*} [Field k] {D dH d₀ : ℕ} {γ K K' : ℝ}

variable {V E L : Type} [Fintype V] [Fintype E] [Fintype L] [AddCommGroup E] [AddCommGroup L]
  (G : LiftedSlots V D (E × L)) (port : E ≃ Fin D) (w : (V × Fin D) × (E × L) → ℕ)

/-- The widths of the two copies of nonlocal segment ties read in each block. -/
abbrev blockDemandWidths := internalWidth (oldPortMatching G port) (groupedWidths port w)

omit [Fintype V] [Fintype E] [Fintype L] in
theorem blockDemandWidths_eq : blockDemandWidths G port w =
    tieWidth (bundleTarget G) (bundlePort G port) (bundleWidths port w) := by
  funext s e
  exact internalWidth_eq_tieWidth G port _ s e

variable (P : RegularArcGraph (Fin D) dH) (hdH : 0 < dH)
  (hconn : (arcSupportGraph P.multiplicity).Connected)
  (F : FixedBlock k tieSource tieTarget (expanderSupply P hdH hconn)
    (realWidths tieMass) (realWidths (expanderMass d₀)) K K')

/-- Independent admitted payload profiles in the blocks of a network. -/
noncomputable abbrev BlockChoices :=
  (s : V × L) → ↥(outerIndices F (blockDemandWidths G port w s))

/-- Every internal edge carries its admitted payload and one selector per
base-identity repetition. -/
noncomputable abbrev blockSupplyWidths (c : BlockChoices G port w P hdH hconn F) :=
  fun s ↦ supplyWidths F (blockDemandWidths G port w s) (c s).val

variable {R : Type*} [CommRing R] (κ : (parameterData F).Entry → R)
  (hκ : (parameterData F).IsSolution κ) (hD : 1 < D) (hd : dH + 1 ≤ d₀)

/-- Evaluate the fixed equations' local maps on the old graph and use the
actual slots of the refreshed graph for the resulting kernel. -/
noncomputable def expanderRefreshStep : Step R (actualWireGraph G w) := by
  let : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  let b := blockDemandWidths G port w
  let I (s : V × L) := ↥(outerIndices F (b s))
  let u (s : V × L) (i : I s) := supplyWidths F (b s) i.val
  let A (s : V × L) (i : I s) (e : Fin D × Fin dH) := Fin (2 ^ u s i e)
  have hp (i : Tie D) : 0 < tieMass i := zero_lt_one
  have hq (e : Fin D × Fin dH) : 0 < expanderMass d₀ e := by
    unfold expanderMass
    exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  let M (s : V × L) (i : I s) (j : Fin D) :=
    fun x y ↦ evalEntry κ (entry F hp (b s) i.val j x y)
  apply actualRefreshStep G port w P.toSlotGraph hD hd A u (fun s i e ↦ (wordIndex (u s i e)).symm) M
  intro s
  exact (identity F κ hκ hp hq (b s)).trans (Finset.sum_coe_sort _ _).symm

end Compression.Refresh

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

/-- Convert the executable admission condition on the outer payload into the
normalized termwise energy inequality needed in the refresh. -/
theorem termWidths_energy (hD : 0 < D) (hd₀ : 0 < d₀) (b : Tie D → ℕ)
    (v : Fin D × Fin dH → ℕ) (hadmit : v ∈ outerIndices F b) :
    (∑ e, (supplyWidths F b v e : ℝ) ^ 2 / ((D : ℝ) / d₀)) ≤
      H' * (∑ t, (b t : ℝ) ^ 2) + F.energyConstant := by
  have hp (t : Tie D) : 0 < Refresh.tieMass t := zero_lt_one
  have hq (e : Fin D × Fin dH) : 0 < Refresh.expanderMass d₀ e :=
    div_pos (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr hd₀)
  have h := energy_le F hp hq b v hadmit
  rw [norm_sq (realWidths (Refresh.expanderMass d₀)) _ (fun e ↦ Rat.cast_pos.mpr (hq e)),
    norm_sq (realWidths Refresh.tieMass) _ (fun t ↦ Rat.cast_pos.mpr (hp t))] at h
  simpa only [realWidths, Refresh.tieMass, Refresh.expanderMass, Rat.cast_one, div_one,
    Rat.cast_div, Rat.cast_natCast] using h

variable {V E L : Type*} [Fintype V] [Fintype E] [Fintype L]
  [AddCommGroup E] [AddCommGroup L]

/-- Equation (7.3) for each admitted collection of expander payloads,
with the selector bits included on every internal supply arc. -/
theorem admitted_actual_energy [Nonempty V] [Nonempty L] (G : LiftedSlots V D (E × L))
    (port : E ≃ Fin D) (hd : dH + 1 ≤ d₀) (hD : 0 < D) (hH' : 0 ≤ H')
    (w : (V × Fin D) × (E × L) → ℕ) (v : V × L → Fin D × Fin dH → ℕ)
    (hadmit : ∀ z, v z ∈ outerIndices F
      (tieWidth (bundleTarget G) (bundlePort G port) (bundleWidths port w) z)) :
    let n := (Fintype.card (V × (E × L)) : ℝ)
    let b := tieWidth (bundleTarget G) (bundlePort G port) (bundleWidths port w)
    let s := fun z ↦ supplyWidths F (b z) (v z)
    (∑ a, (actualWidths hd port w s a : ℝ) ^ 2 / (1 / (n * d₀))) ≤
      (d₀ + 2 * H') * (∑ a, (w a : ℝ) ^ 2 / (1 / (n * D))) + F.energyConstant * n ^ 2 := by
  exact actualWidths_energy_le G port hd hD w _ hH' fun z ↦
    termWidths_energy F hD (by omega) _ _ (hadmit z)

end Compression.DegreeRefresh

namespace Compression.Refresh

open DegreeRefresh SpectralGeometry

variable {k : Type*} [Field k] {D dH d₀ : ℕ} {K K' : ℝ}
variable {V E L : Type} [Fintype V] [Fintype E] [Fintype L] [AddCommGroup E] [AddCommGroup L]
  (G : LiftedSlots V D (E × L)) (port : E ≃ Fin D) (w : (V × Fin D) × (E × L) → ℕ)
  (P : RegularArcGraph (Fin D) dH) (hdH : 0 < dH) (hconn : (arcSupportGraph P.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply P hdH hconn) d₀ K K') (hD : 1 < D) (hd : dH + 1 ≤ d₀)

include hD

/-- Equation (7.3) for every branch of `expanderRefreshStep`. In the block
chosen by `exists_expander_parameters`, the coefficient `K'` equals
`2 * γ * d₀ / dH + 1`, so the leading coefficient is uniform over port counts. -/
theorem expander_branch_energy_le [Nonempty V] [Nonempty L] (hK' : 0 ≤ K')
    (c : BlockChoices G port w P hdH hconn F) :
    let n := (Fintype.card (V × (E × L)) : ℝ)
    (∑ a, (actualWidths hd port w (blockSupplyWidths G port w P hdH hconn F c) a : ℝ) ^ 2 /
      (1 / (n * d₀))) ≤
        (d₀ + 2 * K') * (∑ a, (w a : ℝ) ^ 2 / (1 / (n * D))) + F.energyConstant * n ^ 2 := by
  have ha (z : V × L) := (c z).property
  simp only [blockDemandWidths_eq] at ha
  have he : blockSupplyWidths G port w P hdH hconn F c = fun z ↦ MotifConversion.supplyWidths F
      (tieWidth (bundleTarget G) (bundlePort G port) (bundleWidths port w) z) (c z).val := by
    funext z
    exact congrArg (fun b ↦ MotifConversion.supplyWidths F b (c z).val)
      (congrFun (blockDemandWidths_eq G port w) z)
  rw [he]
  exact
    admitted_actual_energy F G port hd (by omega) hK' w (fun z ↦ (c z).val) ha

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LaneReindex
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relabeling the binary lanes of a wire network

The compression steps split the current lane into fresh port or packing
coordinates and the remaining lane. An additive equivalence on lanes
transports every base displacement, and its inverse recovers each original
width. This gives a network isomorphism and preserves the wire energy.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel Refresh

variable {V A B : Type} {d : ℕ} [AddCommGroup A] [AddCommGroup B]

/-- Relabel all lane displacements using the same additive equivalence. -/
def relane (G : LiftedSlots V d A) (e : A ≃+ B) : LiftedSlots V d B where
  base := G.base
  displacement p := e (G.displacement p)

variable [Fintype V] [Fintype A] [Fintype B]

/-- Inverse lane relabeling identifies both ends and the payload of each
actual wire. Separate slots remain separate edges. -/
noncomputable def relaneIso (G : LiftedSlots V d A) (e : A ≃+ B) (w : (V × Fin d) × A → ℕ) :
    Network.Iso (actualWireGraph (relane G e) (relaneWidths e w)) (actualWireGraph G w) where
  site := (Equiv.refl V).prodCongr e.symm.toEquiv
  edge := ((Equiv.refl V).prodCongr e.symm.toEquiv).prodCongr (Equiv.refl (Fin d))
  src _ := rfl
  dst := by
    rintro ⟨⟨x,g⟩,i⟩
    change ((G.base.target (x,i)).1, e.symm (g + e (G.displacement (x,i)))) = _
    rw [map_add, e.symm_apply_apply]
    rfl
  payload _ := Equiv.refl _

end Compression

namespace NetworkKernel

@[simp] theorem Step.reindexInput_output {N M : Network} {R : Type*} [CommSemiring R]
    (s : Step R N) (input : N.Iso M) (i : s.Choice) :
    ((s.reindexInput input).term i).output = (s.term i).output := rfl

end NetworkKernel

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

/-- Split the consumed port coordinates from the remaining lanes of the state. -/
abbrev splitSlots := relane X.slots (splitBitWord a g)

/-- The original widths after the identical split of lane coordinates. -/
abbrev splitWidths := relaneWidths (splitBitWord a g) X.width

variable (P : RegularArcGraph (Fin (2 ^ a)) dH) (hdH : 0 < dH)
  (hconn : (arcSupportGraph P.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply P hdH hconn) (2 ^ a₀) K K')
  (hD : 1 < 2 ^ a) (hd : dH + 1 ≤ 2 ^ a₀)

/-- Choices of local terms for the dyadic degree refresh, using the split slots and widths of
the current state. -/
abbrev DyadicRefreshChoice := BlockChoices (splitSlots X) (bitWordFinEquiv a) (splitWidths X) P hdH hconn F

/-- The degree-restored state uses the port as part of its new base label. -/
noncomputable def dyadicRefreshNext (c : DyadicRefreshChoice X P hdH hconn F) : State a₀ g where
  Base := X.Base × Fin (2 ^ a)
  baseFintype := inferInstance
  baseNonempty := inferInstance
  baseIndex := State.productIndex X.baseIndex (Equiv.refl (Fin (2 ^ a)))
  slots := degreeRefresh (splitSlots X) P.toSlotGraph hD hd
  width := actualWidths hd (bitWordFinEquiv a) (splitWidths X)
    (blockSupplyWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) P hdH hconn F c)

variable {R : Type*} [CommRing R] (κ : (parameterData F).Entry → R) (hκ : (parameterData F).IsSolution κ)

/-- The exact kernel over an arbitrary solution of the fixed parameter equations,
with every output of the kernel paired with its compression state. -/
noncomputable def dyadicRefreshPass : StatePass R X a₀ g where
  step := (expanderRefreshStep (splitSlots X) (bitWordFinEquiv a) (splitWidths X)
    P hdH hconn F κ hκ hD hd).reindexInput (relaneIso X.slots (splitBitWord a g) X.width)
  next := dyadicRefreshNext X P hdH hconn F hD hd
  output_eq _ := rfl

/-- The degree refresh preserves the exact number of positions on every branch. -/
theorem dyadicRefreshNext_positions (c : DyadicRefreshChoice X P hdH hconn F) :
    (dyadicRefreshNext X P hdH hconn F hD hd c).positions = X.positions := by
  change Fintype.card ((X.Base × Fin (2 ^ a)) × BitWord g) = Fintype.card (X.Base × BitWord (a+g))
  let e := ((Equiv.refl X.Base).prodCongr (splitBitWord a g).toEquiv).trans
    (refreshPositions (bitWordFinEquiv a))
  exact (Fintype.card_congr e).symm

/-- Equation (7.3) with the energy and position count of the compression
state. The leading factor is `2^a₀ + 2 K'`, independent of the old degree
when the block is chosen by `exists_expander_parameters`. -/
theorem dyadicRefreshNext_energy (hK' : 0 ≤ K') (c : DyadicRefreshChoice X P hdH hconn F) :
    (dyadicRefreshNext X P hdH hconn F hD hd c).energy ≤
      ((2 ^ a₀ : ℕ) + 2 * K') * X.energy + F.energyConstant * X.positions ^ 2 := by
  have h := expander_branch_energy_le (splitSlots X) (bitWordFinEquiv a) (splitWidths X)
    P hdH hconn F hD hd hK' c
  dsimp only at h
  have hc : Fintype.card (X.Base × (BitWord a × BitWord g)) = X.positions :=
    relane_card_sites (V := X.Base) (splitBitWord a g)
  rw [hc, relane_sum_widths (splitBitWord a g) X.width
    (fun n ↦ (n : ℝ) ^ 2 / (1 / ((X.positions : ℝ) * (2 ^ a : ℕ))))] at h
  rw [State.energy, dyadicRefreshNext_positions]
  exact h

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkEnergy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Energy of the surviving wires in a shrinking step

Section 7.2 of *VP and VNP differ over every field* applies the six-party
identity separately at each motif, then chooses one layout for the entire
list of terms. The chosen layout retains at most half the total supply
energy. Subdivision into the graph's integral slots incurs the multiplicative
mass loss and a rounding error of at most one quarter per slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.ShrinkEnergy

open SurvivingSlots

variable {M T : Type*} [Fintype M] [Fintype T]

/-- Actual widths on the subdivided genuine arc IDs. -/
def slotWidth (m : T → ℕ) (w : M → Bool → T → ℕ) (layout : Bool) (i : Id M m) : ℕ :=
  splitWidth (w i.2.1 layout i.1) (m i.1) i.2.2

theorem chosen_half (p : ℝ) (q : T → ℝ) (w : M → Bool → T → ℕ) :
    2 * groupEnergy p q w (chosenLayout p q w) ≤
      groupEnergy p q w false + groupEnergy p q w true := by
  unfold chosenLayout
  split_ifs <;> linarith

/-- Scaling the relative masses of Lemma 6.2 by `p` also scales the
additive energy allowance per motif by `1/p`. -/
theorem group_sum_le (w : M → Bool → T → ℕ) (ab cd : M → ℕ) (q : T → ℝ)
    {p H C : ℝ} (hp : 0 < p) (hterm : ∀ m,
      (∑ l : Bool, ∑ e, (w m l e : ℝ) ^ 2 / q e) ≤ H * (3 * (ab m : ℝ) ^ 2 + (cd m : ℝ) ^ 2) + C) :
    groupEnergy p q w false + groupEnergy p q w true ≤
      H * (∑ m, ((ab m : ℝ) ^ 2 / (p / 3) + (cd m : ℝ) ^ 2 / p)) + Fintype.card M * C / p := by
  have hs (m : M) : (∑ e, (w m false e : ℝ) ^ 2 / (p * q e)) +
      (∑ e, (w m true e : ℝ) ^ 2 / (p * q e)) ≤
      H * ((ab m : ℝ) ^ 2 / (p / 3) + (cd m : ℝ) ^ 2 / p) + C / p := by
    have hh := div_le_div_of_nonneg_right (hterm m) hp.le
    rw [Fintype.sum_bool, add_div, Finset.sum_div, Finset.sum_div] at hh
    refine (le_of_eq ?_).trans (hh.trans_eq ?_)
    · rw [add_comm]; simp only [div_div, mul_comm p]
    · rw [div_div_eq_mul_div]; ring
  unfold groupEnergy
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (fun m _ ↦ hs m)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_assoc]

/-- Summed rounding cost after choosing a layout, including every parallel slot. -/
theorem parallel_energy_le (w : M → Bool → T → ℕ) (q : T → ℝ) (m : T → ℕ) (layout : Bool)
    {p p' α : ℝ} (hp : 0 < p) (hp' : 0 < p') (hα : 0 < α) (hq : ∀ e, 0 < q e)
    (hm : ∀ e, 0 < m e) (hmass : ∀ e, α * p * q e ≤ (m e : ℝ) * p') :
    (∑ i : Id M m, (slotWidth m w layout i : ℝ) ^ 2 / p') ≤
      groupEnergy p q w layout / α + Fintype.card M * (∑ e, (m e : ℝ)) / (4 * p') := by
  have one (v : M) (e : T) : (∑ i : Fin (m e), (splitWidth (w v layout e) (m e) i : ℝ) ^ 2 / p') ≤
      (w v layout e : ℝ) ^ 2 / (p * q e) / α + (m e : ℝ) / (4 * p') := by
    apply (splitWidth_energy_le _ _ (hm e) p' hp').trans
    apply add_le_add_left
    rw [div_div, mul_comm (p * q e), ← mul_assoc]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (mul_pos hα hp) (hq e)) (hmass e)
  unfold groupEnergy slotWidth
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun v _ ↦ Finset.sum_le_sum (fun e _ ↦ one v e))).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
  simp [mul_div_assoc]

/-- Substitute each six-party identity, choose the smaller layout, and
regularize the surviving widths. The displayed errors account separately
for splitting the thick bundle, selecting a motif term, and rounding slots. -/
theorem shrinking_step_le (w : M → Bool → T → ℕ) (ab cd : M → ℕ) (q : T → ℝ) (m : T → ℕ)
    {p p' α H C L B : ℝ} (hp : 0 < p) (hp' : 0 < p') (hα : 0 < α) (hH : 0 ≤ H)
    (hq : ∀ e, 0 < q e) (hm : ∀ e, 0 < m e) (hmass : ∀ e, α * p * q e ≤ (m e : ℝ) * p')
    (hdemand : (∑ i, ((ab i : ℝ) ^ 2 / (p / 3) + (cd i : ℝ) ^ 2 / p)) ≤ L + B)
    (hterm : ∀ v, (∑ l : Bool, ∑ e, (w v l e : ℝ) ^ 2 / q e) ≤
      H * (3 * (ab v : ℝ) ^ 2 + (cd v : ℝ) ^ 2) + C) :
    (∑ i : Id M m, (slotWidth m w (chosenLayout p q w) i : ℝ) ^ 2 / p') ≤
      (H / (2 * α)) * L + (H * B + Fintype.card M * C / p) / (2 * α) +
        Fintype.card M * (∑ e, (m e : ℝ)) / (4 * p') := by
  apply (parallel_energy_le w q m _ hp hp' hα hq hm hmass).trans
  apply add_le_add_left
  have h := (chosen_half p q w).trans (group_sum_le w ab cd q hp hterm)
  have h' := h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hdemand hH) _)
  have h₂ : (0 : ℝ) < 2 * α := by positivity
  rw [show H / (2 * α) * L + (H * B + Fintype.card M * C / p) / (2 * α) =
    (H * (L + B) + Fintype.card M * C / p) / (2 * α) by ring]
  apply (le_div_iff₀ h₂).mpr
  simpa [mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv, hα.ne'] using h'

end Compression.ShrinkEnergy

namespace Compression.PackingData

open ShrinkEnergy SurvivingSlots

variable {V H Tag L : Type*} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L] [Nonempty V]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Equation (7.2) for an actual packed graph. Each motif uses one selected
supply term. The chosen layout is shared by every motif. The error coefficient
depends only on the degrees, number of color bits, relative masses, subdivision
and fixed conversion constants. -/
theorem packed_energy_le (P : PackingData V H Tag L d c) (hc : 2 ≤ c) (hd : 0 < d)
    {d' : ℕ} (hd' : 0 < d')
    (number : P.BundleNumbering) (old : Arc V H Tag L d c → ℕ) (w : P.Motif → Bool → Fin 4 → ℕ)
    (q : Fin 4 → ℝ) (m : Fin 4 → ℕ) {α factor C : ℝ} (hα : 0 < α) (hf : 0 ≤ factor)
    (hq : ∀ e, 0 < q e) (hm : ∀ e, 0 < m e)
    (hmass : ∀ e, α * equalArcMass (Position V H Tag L c) d * q e ≤
      (m e : ℝ) * equalArcMass (Site V Tag L) d')
    (hterm : ∀ v, (∑ l : Bool, ∑ e, (w v l e : ℝ) ^ 2 / q e) ≤
      factor * (3 * (P.abWidth number old v : ℝ) ^ 2 + (old v.1 : ℝ) ^ 2) + C) :
    let p := equalArcMass (Position V H Tag L c) d
    let p' := equalArcMass (Site V Tag L) d'
    (∑ i : Id P.Motif m, (slotWidth m w (chosenLayout p q w) i : ℝ) ^ 2 / p') ≤
      factor / (2 * α) * (∑ a, (old a : ℝ) ^ 2 / p) +
        roundingConstant d d' (pieceCount d c) factor C α m *
          (Fintype.card (Position V H Tag L c) : ℝ) ^ 2 := by
  intro p p'
  have hp : 0 < p := one_div_pos.mpr
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hd))
  have hp' : 0 < p' := one_div_pos.mpr
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hd'))
  have he := shrinking_step_le w (P.abWidth number old) (fun v ↦ old v.1) q m hp hp' hα hf
    hq hm hmass (P.demand_energy_le hc hd number old hp) hterm
  rw [add_assoc] at he
  apply he.trans (add_le_add_right _ _)
  apply errors_quadratic
  · exact Fintype.card_le_of_injective (fun x : Site V Tag L ↦ (⟨x, 0, 0⟩ : Position V H Tag L c))
      fun _ _ h ↦ congrArg Prod.fst h
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Fintype.card_le_of_injective
      (fun x : Site V Tag L ↦ (⟨x, 0, 0⟩ : Position V H Tag L c)) fun _ _ h ↦ congrArg Prod.fst h)
  · refine (Fintype.card_le_of_injective Subtype.val (Subtype.val_injective (p := _))).trans_eq ?_
    simp only [Arc, Position, Fintype.card_prod, Fintype.card_fin]
    ring
  · exact hf
  · exact hα

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStateInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.sourcePosition_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.Compression.translateArc_add _root_.OAI.Computability.VPVNP.Compression.translateArc_zero _root_.OAI.Computability.VPVNP.Compression.translateSite_add _root_.OAI.Computability.VPVNP.Compression.translateSite_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reindexing the actual input of a shrinking pass

The state network numbers an outgoing edge by a full site and a slot.
Appendix C writes the same edge in color, slot-label, tag and remaining-lane
coordinates. The following relabelling identifies both incident sites and
the entire payload of each directed edge, including parallel edges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel

namespace State

variable {a g : ℕ} (X : State a (packingLaneBits a g))

/-- Packing the input coordinates preserves the count of processor sites. -/
theorem positions_packing :
    X.positions = Fintype.card (Position X.Base (BitWord a) (BitWord (packingTagBits (2 ^ a)))
      (BitWord g) (2 * 2 ^ a + 1)) :=
  (Fintype.card_congr (packingInputSites X.Base a g)).symm

/-- The old sum in the shrinking estimate is exactly the input state's energy. -/
theorem energy_packingWidth :
    X.energy = ∑ e, (X.packingWidth e : ℝ) ^ 2 /
      ShrinkEnergy.equalArcMass (Position X.Base (BitWord a) (BitWord (packingTagBits (2 ^ a)))
        (BitWord g) (2 * 2 ^ a + 1)) (2 ^ a) := by
  unfold energy ShrinkEnergy.equalArcMass
  rw [X.positions_packing]
  apply Fintype.sum_equiv (packingArcEquiv X.Base a g)
  intro e
  simp [packingWidth]

end State
end Compression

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
/-- Number of packing-tag bits for a graph whose degree is two to the given exponent. -/
abbrev J (a : ℕ) := packingTagBits (2^a)
/-- A site after shrinking, consisting of a base vertex, packing tag, and residual lane. -/
abbrev Packed (V : Type) (a g : ℕ) := Site V (BitWord (J a)) (BitWord g)

/-- The packed vertex combines the promoted tag and remaining lane. -/
def packedIndex (order : V ≃ Fin n) : Packed V a g ≃ Fin (n * (2^(J a) * 2^g)) :=
  (order.prodCongr (((bitWordFinEquiv (J a)).prodCongr (bitWordFinEquiv g)).trans
    finProdFinEquiv)).trans finProdFinEquiv

end CompressorRecords.Shrink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotBundleNumbering
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lane-independent combinatorial orders of the packed wires

For each base arc and source tag, order the old thick wires and the assigned
motifs at source-site lane zero. The order at every other lane is the transport
of that order. Thus the combinatorial identifiers used for Appendix E's scans
agree under translations even when the actual field widths vary by lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {V Tag L : Type*} {d : ℕ} [AddCommGroup L]

namespace PackingData

variable {V H Tag L : Type} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- The old thick–thick wires also form complete translation orbits. -/
def translateThickWire (a : P.ThickWire) (g : L) : P.ThickWire :=
  ⟨translateArc a.1 g, by simpa only [actual_translate,sourcePosition_translate,thick_translate]
    using a.2⟩

def thickBundleAction : BundleAction P.ThickWire (fun a ↦ a.1.1) where
  move := P.translateThickWire
  zero a := Subtype.ext (translateArc_zero a.1)
  add a g h := Subtype.ext (translateArc_add a.1 g h)
  port_move _ _ := rfl

/-- Transport the common endpoint order of the old thick wires from lane zero. -/
def laneThickNumbering (initial : P.ThickNumbering) : P.ThickNumbering :=
  P.thickBundleAction.numbering initial

/-- At fixed source site and arc, the old thick wire is specified by its
color word and slot-coordinate label. -/
def thickFiberIndex (b : Site V Tag L × Fin d) (x : P.ThickFiber b) : Fin (2 ^ c * d) :=
  finProdFinEquiv (bitWordFinEquiv c x.1.1.2.1, P.slotLabel x.1.1.2.2)

theorem thickFiberIndex_injective (b : Site V Tag L × Fin d) :
    Function.Injective (P.thickFiberIndex b) := by
  intro x y h
  have he := finProdFinEquiv.injective h
  exact Subtype.ext (Subtype.ext (Prod.ext (x.2.trans y.2.symm)
    (Prod.ext ((bitWordFinEquiv c).injective (congrArg Prod.fst he))
      (P.slotLabel.injective (congrArg Prod.snd he)))))

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Use the same integer-sorted list of old wires at both bundle ends and in
every translated lane. -/
def sortedThickNumbering (hc : 2 ≤ c) : P.ThickNumbering :=
  P.laneThickNumbering fun b ↦ keyNumbering (P.thickFiberIndex b)
    (P.thickFiberIndex_injective b) (P.card_thick_fiber hc b)

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native computation of shrinking placement rows

Scan old positions in their original order. Four reads recover the greedy color and
offset and the selected outgoing base slot's mate and shift. The resulting four
columns give the layout owner, the thickness bit, the assigned bundle's outgoing
index, and its target site. The bundle's source site is the quotient of its index by
the degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Unsigned word quotient used to remove low fields when decoding a shrinking position. -/
def div (x y : Word w) := BinaryOp.div.eval x y
/-- Unsigned word remainder used to isolate a low field or a single color bit. -/
def mod (x y : Word w) := BinaryOp.mod.eval x y

/-- Arithmetic selection in the word ring, used with zero-or-one selectors. -/
def select (bit zeroValue oneValue : Word w) := zeroValue + bit * (oneValue - zeroValue)

@[simp] theorem select_zero (x y : Word w) : select 0 x y = x := by simp [select]
@[simp] theorem select_one (x y : Word w) : select 1 x y = y := by simp [select]

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

@[simp] theorem div_val (x y : Word w) : (div x y).val = x.val/y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)

@[simp] theorem mod_val (x y : Word w) : (mod x y).val = x.val%y.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IncidenceMemory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Initial packed incidence memory for a formula graph -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence

open VPVNP Compression CompressorRecords DescriptorSpace BurstRAM CursorRAM
open scoped Classical
noncomputable section

/-- Initialize the six arrays and retain the caller's words elsewhere. -/
def install {w : ℕ} (a g r start : ℕ) (m : Memory w) : Memory w := fun x =>
  let N := rows a g r
  if start ≤ x ∧ x < start+6*N then
    CursorRAM.encode w (column a g r (Fin.ofNat 6 ((x-start)/N)) ((x-start)%N))
  else m x

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRowRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The assignment's trace event, a memory read carrying its address and observed word for a
load, or one private tick for another operation. -/
def RHS.event (m : Memory w) (rs : Regs w r) : RHS r k → Event w
  | .read a => .read (rs a) (m (rs a).val)
  | _ => .tick

/-- Execute the assignments in order against the same entry memory, returning the chronological
events and the final register values. -/
def evaluate (pub : Fin k → Word w) (s : Word w) (m : Memory w) :
    List (Assign r k) → Regs w r → List (Event w) × Regs w r
  | [], rs => ([],rs)
  | a :: rest, rs =>
    let next := evaluate pub s m rest (Function.update rs a.dst (a.rhs.value pub s m rs))
    (a.rhs.event m rs :: next.1, next.2)

/-- The register file obtained by running the recipe's assignments from zeroed registers on the
supplied public words, state and entry memory. -/
def Recipe.values (R : Recipe r k g) (pub : Fin k → Word w) (s : Word w) (m : Memory w) :=
  (evaluate pub s m R.lines (fun _ ↦ 0)).2

/-- The computed destination address read from the final register file before row storage
begins. -/
def Recipe.address (R : Recipe r k g) (pub : Fin k → Word w) (s : Word w) (m : Memory w) :=
  R.values pub s m R.dest

/-- The words written to the directory, read from the final registers in tag, start, stop and
parameter order. -/
def Recipe.words (R : Recipe r k g) (pub : Fin k → Word w) (s : Word w) (m : Memory w) :=
  R.fields.map (R.values pub s m)

def storeLog (dest : Word w) : List (Word w) → List (Event w)
  | [] => []
  | v :: vs => .write dest v :: .tick :: storeLog (dest+1) vs

/-- Trace of the recipe's assignment events, pointer setup, consecutive row writes and state
advance, with return value `s + 1`. -/
def Recipe.report (R : Recipe r k g) (pub : Fin k → Word w) (s : Word w) (m : Memory w) : Report w :=
  ⟨(evaluate pub s m R.lines (fun _ ↦ 0)).1 ++ [.tick,.tick] ++
    storeLog (R.address pub s m) (R.words pub s m) ++ [.tick,.tick],some (s+1)⟩

end CompressorRecords.RowRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPhaseRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Compute the formula's machine word in the current level and entry memory. A load reads
memory at the address obtained by evaluating its subexpression. -/
def Expr.eval (pub : Fin 5 → Word w) (state : Word w) (m : Memory w) : Expr → Word w
  | .lit n => (n : Word w)
  | .publicWord i => pub i
  | .state => state
  | .load a => m (a.eval pub state m).val
  | .binary op a b => op.eval (a.eval pub state m) (b.eval pub state m)

/-- Form the unsigned integer quotient of the two word values computed by planner expressions. -/
def Expr.div := Expr.binary .div

/-- Number of consecutive scratch registers used to compile this expression. Binary operations
keep the left result while compiling the right operand one register later. -/
def Expr.slots : Expr → ℕ
  | .lit _ => 2
  | .publicWord _ | .state => 1
  | .load a => a.slots
  | .binary _ a b => max a.slots (1+b.slots)

def digits (dst one : Fin r) (n : ℕ) : List (Assign r 5) :=
  if n = 0 then [⟨dst,.literal 0⟩]
  else digits dst one (n/2) ++ [⟨dst,.binary .add dst dst⟩] ++
    (if n%2 = 0 then [] else [⟨dst,.binary .add dst one⟩])
termination_by n
decreasing_by omega

/-- The scratch register at `start` holds the result. A right subexpression
begins one register later and may reuse the left subexpression's temporaries. -/
def Expr.compile (slot : ℕ → Fin r) (start : ℕ) : Expr → List (Assign r 5)
  | .lit n => [⟨slot (start+1),.literal 1⟩] ++ digits (slot start) (slot (start+1)) n
  | .publicWord i => [⟨slot start,.publicWord i⟩]
  | .state => [⟨slot start,.state⟩]
  | .load a => a.compile slot start ++ [⟨slot start,.read (slot start)⟩]
  | .binary op a b => a.compile slot start ++ b.compile slot (start+1) ++
      [⟨slot start,.binary op (slot start) (slot (start+1))⟩]

def Phase.scratch (P : Phase g) := Finset.univ.sup fun j ↦ (P.formulas j).slots
/-- Number of planner registers needed for the row address, its `g + 3` fields and the largest
scratch interval used by any one formula. -/
def Phase.registerCount (P : Phase g) := P.scratch + g + 4

def Phase.out (P : Phase g) (j : Fin (g+4)) : Fin P.registerCount :=
  ⟨j.val,by have := j.isLt; unfold Phase.registerCount; omega⟩

def Phase.slot (P : Phase g) (i : ℕ) : Fin P.registerCount :=
  ⟨(g+4+i) % P.registerCount, Nat.mod_lt _ (by unfold Phase.registerCount; omega)⟩

def Phase.emit (P : Phase g) (i : Fin (g+4)) : List (Assign P.registerCount 5) :=
  (P.formulas i).compile P.slot 0 ++ [⟨P.out i,.copy (P.slot 0)⟩]

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFormulaRow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native publication of a consecutive row of computed descriptor fields

The finite program evaluates the destination and all field expressions against
entry memory before performing any store. The program works at every word width
and its instruction and probe counts depend only on the expressions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM RowRecipe
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.emit)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.out)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.formulas)

namespace FormulaRow

variable {g w : ℕ} (R : FormulaRow g)

/-- Compile the row's destination and fields into a recipe that publishes the tag, interval,
and parameters. -/
def recipe : Recipe R.carrier.registerCount 5 g where
  lines := ((List.finRange (g+4)).map paramIndex).flatMap (Phase.emit R.carrier)
  dest := Phase.out R.carrier (paramIndex 0)
  tag := Phase.out R.carrier (paramIndex (0 : Fin (g+3)).succ)
  start := Phase.out R.carrier (paramIndex (0 : Fin (g+2)).succ.succ)
  stop := Phase.out R.carrier (paramIndex (0 : Fin (g+1)).succ.succ.succ)
  params i := Phase.out R.carrier (paramIndex i.succ.succ.succ.succ)

end FormulaRow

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

/-- Catalog entry for one guarded call at cursor zero. -/
def worker (F : Shape) : Schedule.Pass :=
  ⟨_, _, _, (publisher F).recipe.table⟩

end CompressorRecords.DescriptorHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionProcedure
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composing exact compressor procedures

A procedure consumes a fixed number of lane coordinates and carries bounds
independent of the input widths and network order. Its execution tree
retains the exact local kernel at every substep. The position divisors
multiply under composition, as do the leading energy coefficients.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {R : Type*} [CommSemiring R]

/-- Uniform cost and output bounds on an exact execution tree. -/
structure Procedure (R : Type*) [CommSemiring R] (a b k κ : ℕ) (μ : ℝ) where
  divisor_pos : 0 < κ
  gain_nonneg : 0 ≤ μ
  /-- Nonnegative coefficient multiplying the square of the input position count in the energy
  bound for every output branch. -/
  error : ℝ
  error_nonneg : 0 ≤ error
  /-- Construct the execution tree from a state with `n = k + g` lane coordinates. Every
  terminal state has degree exponent `b` and `g` lane coordinates. -/
  run (g n : ℕ) (h : n = k + g) (X : State a n) : StateExecution R b g X
  positions : ∀ g n h X (z : (run g n h X).Choices),
    X.positions = κ * ((run g n h X).finalState z).positions
  energy : ∀ g n h X (z : (run g n h X).Choices),
    ((run g n h X).finalState z).energy ≤ μ * X.energy + error * (X.positions : ℝ) ^ 2

namespace Procedure

/-- A single exact tensor substep with input-independent energy and count estimates. -/
def ofPass {a b k κ : ℕ} {μ C : ℝ} (hκ : 0 < κ) (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (f : ∀ g (X : State a (k + g)), StatePass R X b g)
    (hcount : ∀ g X (i : (f g X).step.Choice), X.positions = κ * ((f g X).next i).positions)
    (henergy : ∀ g X (i : (f g X).step.Choice),
      ((f g X).next i).energy ≤ μ * X.energy + C * (X.positions : ℝ) ^ 2) :
    Procedure R a b k κ μ where
  divisor_pos := hκ
  gain_nonneg := hμ
  error := C
  error_nonneg := hC
  run g n h X := by
    subst n
    exact .more (f g X) fun i => .done ((f g X).next i)
  positions g n h X z := by
    subst n
    exact hcount g X z.1
  energy g n h X z := by
    subst n
    exact henergy g X z.1

def stop {a g n : ℕ} (h : n = g) (X : State a n) : StateExecution R a g X := by
  cases h
  exact .done X

theorem stop_positions {a g n : ℕ} (h : n = g) (X : State a n)
    (z : (stop (R := R) h X).Choices) : ((stop h X).finalState z).positions = X.positions := by
  cases h
  rfl

theorem stop_energy {a g n : ℕ} (h : n = g) (X : State a n)
    (z : (stop (R := R) h X).Choices) : ((stop h X).finalState z).energy = X.energy := by
  cases h
  rfl

/-- An empty schedule preserves the entire state. -/
def id (R : Type*) [CommSemiring R] (a : ℕ) : Procedure R a a 0 1 1 where
  divisor_pos := one_pos
  gain_nonneg := zero_le_one
  error := 0
  error_nonneg := le_rfl
  run g _ h X := stop (h.trans (Nat.zero_add g)) X
  positions g _ h X z := by rw [one_mul, stop_positions (h.trans (Nat.zero_add g)) X z]
  energy g _ h X z := by
    rw [one_mul, zero_mul, add_zero, stop_energy (h.trans (Nat.zero_add g)) X z]

/-- The later step's order error is bounded by the squared original order,
since the earlier step has a positive integer position divisor. -/
def seq {a b c k l p q : ℕ} {μ ν : ℝ} (P : Procedure R a b k p μ)
    (Q : Procedure R b c l q ν) : Procedure R a c (k + l) (p * q) (ν * μ) where
  divisor_pos := Nat.mul_pos P.divisor_pos Q.divisor_pos
  gain_nonneg := mul_nonneg Q.gain_nonneg P.gain_nonneg
  error := ν * P.error + Q.error
  error_nonneg := add_nonneg (mul_nonneg Q.gain_nonneg P.error_nonneg) Q.error_nonneg
  run g n h X :=
    (P.run (l+g) n (h.trans (Nat.add_assoc k l g)) X).bind fun z =>
      Q.run g (l+g) rfl ((P.run (l+g) n (h.trans (Nat.add_assoc k l g)) X).finalState z)
  positions g n h X :=
    (P.run (l+g) n (h.trans (Nat.add_assoc k l g)) X).forall_final_bind
      (fun z => Q.run g (l+g) rfl ((P.run (l+g) n (h.trans (Nat.add_assoc k l g)) X).finalState z))
      (fun Y => X.positions = p*q*Y.positions) fun z y => by
      rw [P.positions _ _ _ X z, Q.positions _ _ _ _ y, Nat.mul_assoc]
  energy g n h X :=
    (P.run (l+g) n (h.trans (Nat.add_assoc k l g)) X).forall_final_bind
      (fun z => Q.run g (l+g) rfl ((P.run (l+g) n (h.trans (Nat.add_assoc k l g)) X).finalState z))
      (fun Y => Y.energy ≤ ν*μ*X.energy + (ν*P.error + Q.error) * (X.positions : ℝ)^2)
      fun z y => by
      let M := (P.run (l+g) n (h.trans (Nat.add_assoc k l g)) X).finalState z
      have hM := P.energy _ _ _ X z
      have hc : M.positions ≤ X.positions := by
        rw [P.positions _ _ _ X z]
        exact Nat.le_mul_of_pos_left _ P.divisor_pos
      have hc' : (M.positions : ℝ) ≤ X.positions := by exact_mod_cast hc
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg M.positions (α := ℝ)) hc' 2
      calc
        _ ≤ ν * M.energy + Q.error * (M.positions : ℝ) ^ 2 := Q.energy _ _ _ _ y
        _ ≤ ν * (μ * X.energy + P.error * (X.positions : ℝ) ^ 2) +
            Q.error * (X.positions : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hM Q.gain_nonneg)
            (mul_le_mul_of_nonneg_left hpow Q.error_nonneg)
        _ = _ := by ring

end Procedure
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PackedSubdivision
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Masses and subdivision counts of an actual packed graph

The color bits and old slot label give exactly `K = 2^c*d` old positions
per packed site. Section 7.2 consequently computes the new arc mass from
the old arc mass and the two degrees alone.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open ShrinkEnergy SlotSubdivision

variable {V H Tag L : Type*} {d c : ℕ}
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]

/-- The number of old positions per packed site is the number of choices
of color word times the number of choices of the old slot label. -/
theorem card_positions (P : PackingData V H Tag L d c) :
    Fintype.card (Position V H Tag L c) = Fintype.card (Site V Tag L) * (2 ^ c * d) := by
  have hH : Fintype.card H = d := (Fintype.card_congr P.slotLabel).trans (Fintype.card_fin _)
  simp only [Position, BitWord, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, hH]

/-- Actual masses satisfy `p' = pKd/d'`. -/
theorem equalArcMass_packed (P : PackingData V H Tag L d c) (hd : 0 < d) (d' : ℕ) :
    equalArcMass (Site V Tag L) d' =
      equalArcMass (Position V H Tag L c) d * ((2 ^ c * d : ℕ) * (d : ℝ)) / d' := by
  let S : ℝ := (2 ^ c * d : ℕ) * (d : ℝ)
  have hS : S ≠ 0 := by dsimp only [S] <;> positivity
  rw [equalArcMass, equalArcMass, P.card_positions, Nat.cast_mul, mul_assoc]
  change 1 / (_ * (d' : ℝ)) = 1 / (_ * S) * S / d'
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (Fintype.card (Site V Tag L) : ℝ)⁻¹ * (S⁻¹ * S) * (d' : ℝ)⁻¹ := by
      rw [inv_mul_cancel₀ hS]
      ring
    _ = _ := by ring

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkMotif
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Converting the six-party demands over every field

The spectral CAT(0) inequality for this motif gives exact base identities
and the term energy estimate used to shrink a packed graph in Section 7.2.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.ShrinkMotif

open WireTensor MotifGrid MotifBlocks MotifConversion

variable {k : Type*} [Field k]

variable {H' : ℝ} (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')

/-- Per-term energy budget in the indexing used by the packed graph. -/
theorem term_energy_le (ab cd : ℕ) {v : Bool × Fin 4 → ℕ}
    (hv : v ∈ outerIndices B (demandWidths ab cd)) :
    (∑ l : Bool, ∑ e, (supplyWidths B (demandWidths ab cd) v (l,e) : ℝ) ^ 2 /
      (relativeMass e : ℝ)) ≤
      H' * (3 * (ab : ℝ) ^ 2 + (cd : ℝ) ^ 2) + B.energyConstant := by
  have h := energy_le B demandMass_pos supplyMass_pos _ v hv
  rw [norm_sq (realWidths supplyMass) _ (fun e ↦ Rat.cast_pos.mpr (supplyMass_pos e)),
    norm_sq (realWidths demandMass) _ (fun i ↦ Rat.cast_pos.mpr (demandMass_pos i)),
      Fintype.sum_prod_type, Fintype.sum_bool] at h
  simpa [demandWidths, demandMass, realWidths, supplyMass, div_div_eq_mul_div, add_comm, mul_comm]
    using h

end Compression.ShrinkMotif

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PackedShrinkStep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quadratic energy bound for the actual shrinking step

The degree threshold in Section 7.2 works for every packed graph with the
same old degree and number of color bits. Each list of admitted six-party
terms determines a single layout. With the paper's floor subdivisions, the
energy of its numbered outgoing arcs (including the zero-width dummies)
satisfies equation (7.2), with a constant independent of the old widths and
of the number of positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open MotifGrid MotifBlocks MotifConversion ShrinkMotif ShrinkEnergy SurvivingSlots

variable {V H Tag L : Type} {d c d' : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable {k : Type*} [Field k] {factor δ : ℝ}
variable (P : PackingData V H Tag L d c)
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (number : P.BundleNumbering) (old : Arc V H Tag L d c → ℕ)
variable (choice : ∀ m : P.Motif,
  ↥(outerIndices B (demandWidths (P.abWidth number old m) (old m.val))))

/-- The energy of the genuine, subdivided arc identifiers before reindexing. -/
theorem packed_energy_from_terms [Nonempty V] (hc : 2 ≤ c) (hd : 0 < d)
    (ready : Ready d c d' δ) (hδ : δ < 1) (hfactor : 0 ≤ factor) :
    let p := equalArcMass (Position V H Tag L c) d
    let p' := equalArcMass (Site V Tag L) d'
    let w := P.termWidths B number old choice
    let l := chosenLayout p (fun e ↦ (relativeMass e : ℝ)) w
    let m := subdivisions d c d'
    (∑ i : Id P.Motif m, (slotWidth m w l i : ℝ) ^ 2 / p') ≤
      factor / (2 * (1 - δ)) * (∑ a, (old a : ℝ) ^ 2 / p) +
        roundingConstant d d' (pieceCount d c) factor B.energyConstant (1 - δ) m *
          (Fintype.card (Position V H Tag L c) : ℝ) ^ 2 := by
  apply P.packed_energy_le hc hd ready.degree_pos number old _ _ _ (sub_pos.mpr hδ) hfactor
    (fun e ↦ Rat.cast_pos.mpr (relativeMass_pos e)) ready.count_pos
  · apply ready.mass _ (P.equalArcMass_packed hd d')
    exact one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hd))
  · exact fun m ↦ term_energy_le B _ _ (choice m).property

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing one fixed compression block

Section 7.4 chooses the number of shrinking steps before their output
degrees. The refresh multiplier depends only on the common expander bound,
the expander degree and the fixed initial degree. Each subsequent power of
two can therefore be chosen large enough to represent the four supply masses,
and the last one can be an order of the common expander family.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open SpectralGeometry

theorem shrink_constants :
    (31 / 16 : ℝ) < shrinkComparison ∧ 0 < shrinkLoss ∧ shrinkLoss < 1 ∧
      shrinkComparison < 2 * (1 - shrinkLoss) ∧
      shrinkMultiplier = 126 / 127 ∧ 0 < shrinkMultiplier ∧ shrinkMultiplier < 1 := by
  norm_num [shrinkComparison, shrinkLoss, shrinkMultiplier]

variable {k : Type*} [Field k]

namespace BlockSchedule

variable (S : BlockSchedule k)

/-- Number of lane bits consumed by the whole block, including the port index. -/
def laneBits : ℕ := (∑ i : Fin S.steps, packingLaneBits (S.degreeExponent i.castSucc) 0) +
  S.degreeExponent (Fin.last S.steps)

/-- Number of old positions per final position; refresh keeps all the positions. -/
def positionFactor : ℕ := ∏ i : Fin S.steps, packingFactor (S.degreeExponent i.castSucc)

theorem degree_bounds : 2 ≤ S.baseDegree ∧ 2 ^ S.expanderExponent + 1 ≤ S.baseDegree := by
  have h := Nat.two_pow_pos S.expanderExponent
  rw [baseDegree, S.initial, pow_succ]
  omega

/-- The scheduled exponent at an index, with later indices held at the
last exponent. This permits sums over ordinary half-open index ranges. -/
def exponentAt (i : ℕ) : ℕ := S.degreeExponent ⟨min i S.steps, by omega⟩

theorem exponentAt_castSucc (i : Fin S.steps) :
    S.exponentAt i.val = S.degreeExponent i.castSucc := by
  simp only [exponentAt, min_eq_left i.isLt.le]
  rfl

end BlockSchedule
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionBlock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing one block of scheduled compression

The shrinking steps are composed in their chosen order. Each step retains
its execution tree for every branch of the preceding exact kernel. The final
refresh restores the initial degree. The procedure consumes the sum of the
scheduled lane lengths, divides the number of positions by their packing
product, and multiplies the leading energy coefficient by the quarter-bound
factor of Section 7.4.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {R : Type*} [CommSemiring R]

/-- Change the presentation of equal indices without changing the exact procedure. -/
def Procedure.reindex {a b k p a' b' k' p' : ℕ} {μ μ' : ℝ} (P : Procedure R a b k p μ)
    (ha : a = a') (hb : b = b') (hk : k = k') (hp : p = p') (hμ : μ = μ') :
    Procedure R a' b' k' p' μ' := ha ▸ hb ▸ hk ▸ hp ▸ hμ ▸ P

@[simp] theorem Procedure.error_reindex {a b k p a' b' k' p' : ℕ} {μ μ' : ℝ}
    (P : Procedure R a b k p μ) (ha : a = a') (hb : b = b') (hk : k = k')
    (hp : p = p') (hμ : μ = μ') : (P.reindex ha hb hk hp hμ).error = P.error := by
  subst a' b' k' p' μ'
  rfl

namespace BlockSchedule

variable {k : Type*} [Field k] (S : BlockSchedule k)

/-- One shrinking procedure per scheduled step, advancing to the next degree exponent with the
prescribed lane consumption, position divisor and shrinking energy multiplier. -/
abbrev ShrinkProcedures (R : Type*) [CommSemiring R] :=
  ∀ i : Fin S.steps, Procedure R (S.degreeExponent i.castSucc) (S.degreeExponent i.succ)
    (packingLaneBits (S.degreeExponent i.castSucc) 0)
    (packingFactor (S.degreeExponent i.castSucc)) shrinkMultiplier

/-- The final block procedure restoring the initial degree exponent, consuming the final
exponent in lane coordinates and preserving the number of positions with the scheduled
refresh multiplier. -/
abbrev RefreshProcedure (R : Type*) [CommSemiring R] :=
  Procedure R (S.degreeExponent (Fin.last S.steps)) (S.degreeExponent 0)
    (S.degreeExponent (Fin.last S.steps)) 1
    (refreshMultiplier S.baseDegree (2 ^ S.expanderExponent) S.poincare)

/-- The first `j` shrinking procedures in the fixed block. -/
noncomputable def shrinkPrefix (shrink : S.ShrinkProcedures R) (j : ℕ) (hj : j ≤ S.steps) :
    Procedure R (S.degreeExponent 0) (S.exponentAt j)
      (∑ i ∈ Finset.range j, packingLaneBits (S.exponentAt i) 0)
      (∏ i ∈ Finset.range j, packingFactor (S.exponentAt i)) (shrinkMultiplier ^ j) :=
  match j with
  | 0 => (Procedure.id R (S.degreeExponent 0)).reindex rfl
      (by unfold exponentAt; apply congrArg S.degreeExponent; ext; simp) (by simp) (by simp) (by simp)
  | j + 1 =>
    let i : Fin S.steps := ⟨j, hj⟩
    let previous := shrinkPrefix shrink j (by omega)
    let step := (shrink i).reindex (S.exponentAt_castSucc i).symm
      (show S.degreeExponent i.succ = S.exponentAt (j+1) by
        simp only [exponentAt, min_eq_left hj]; rfl)
      (congrArg (packingLaneBits · 0) (S.exponentAt_castSucc i).symm)
      (congrArg packingFactor (S.exponentAt_castSucc i).symm) rfl
    (previous.seq step).reindex rfl rfl (by rw [Finset.sum_range_succ])
      (by rw [Finset.prod_range_succ]) (by rw [pow_succ'])

/-- Run every shrinking procedure and then the refresh, keeping its exact
state execution for every possible term selection. -/
noncomputable def assembleBlock (shrink : S.ShrinkProcedures R) (refresh : S.RefreshProcedure R) :
    Procedure R (S.degreeExponent 0) (S.degreeExponent 0) S.laneBits S.positionFactor
      (refreshMultiplier S.baseDegree (2 ^ S.expanderExponent) S.poincare * shrinkMultiplier ^ S.steps) :=
  let all := (S.shrinkPrefix shrink S.steps le_rfl).reindex rfl
    (show S.exponentAt S.steps = S.degreeExponent (Fin.last S.steps) by
      simp only [exponentAt, min_self]; rfl) rfl rfl rfl
  (all.seq refresh).reindex rfl rfl
    (by simp only [laneBits, ← Fin.sum_univ_eq_sum_range, S.exponentAt_castSucc])
    (by simp only [positionFactor, ← Fin.prod_univ_eq_prod_range, S.exponentAt_castSucc, Nat.mul_one]) rfl

end BlockSchedule
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionPowers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.Procedure.error_reindex _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Repeating an exact compressor block

Theorem 7.1 of *VP and VNP differ over every field* repeats the same block
along every branch of its tensor expansion. For the energy estimate (7.4),
adding a fixed multiple of the squared position count to the energy makes
this quantity contract by a factor of four at each block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Procedure

variable {R : Type*} [CommSemiring R] {a k κ : ℕ} {μ : ℝ} (P : Procedure R a a k κ μ)

/-- Execute the same block `T` times, consuming `T*k` lanes and retaining
`g` unused lanes. Each continuation receives its own selected output state. -/
def repeatExecution (g : ℕ) : (T n : ℕ) → n = T * k + g → (X : State a n) →
    StateExecution R a g X
  | 0, n, h, X => (Procedure.id R a).run g n (by simpa using h) X
  | t + 1, n, h, X =>
    let E := P.run (t * k + g) n (by rw [h, Nat.succ_mul]; omega) X
    E.bind fun z => repeatExecution g t (t * k + g) rfl (E.finalState z)

/-- For an input with at least `T*k` lanes, keep exactly the unused suffix.
This is the lane-count convention in Theorem 7.1. -/
def repeatWithLanes (T n : ℕ) (h : T * k ≤ n) (X : State a n) :
    StateExecution R a (n - T * k) X :=
  P.repeatExecution (n - T * k) T n (Nat.add_sub_of_le h).symm X

end Compression.Procedure

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RefreshHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- An integral constant large enough for both refreshed widths and expander entry degrees. -/
noncomputable def refreshLengthConstant := max 1 (max (Fintype.card (Tie (2 ^ a)))
  ⌈max ((2 ^ a : ℕ) : ℝ) (Real.sqrt ((((2 ^ a : ℕ) : ℝ) / (2 ^ a₀ : ℕ)) *
    (K' * Fintype.card (Tie (2 ^ a)) + max 0 F.energyConstant)))⌉₊)

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionTemplates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The fixed equations for one compressor block

The shrinking identities all use the same six-party template, independently
of the base degree. The degree refresh uses one template on the chosen
port graph. Tagging their parameter and equation indices gives a single
finite system over the integers, fixed before the input network or the
number of iterations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.BlockSchedule

open MotifBlocks MotifGrid MotifConversion

variable {k : Type*} [Field k] (S : BlockSchedule k)

/-- Port order exponent at the last shrinking step. -/
abbrev portExponent := S.degreeExponent (Fin.last S.steps)

theorem portComparison_pos : 0 < S.portComparison := by
  unfold portComparison baseDegree
  positivity [S.poincare_pos]

end Compression.BlockSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RefreshProcedure
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.Procedure.error_reindex _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running the fixed refresh template

The refresh at the end of a block consumes the port-index coordinates and
restores the degree from the last exponent in the chosen schedule. Its
energy error uses only the fixed refresh template.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.BlockSchedule.Templates

open MotifConversion Refresh DegreeRefresh

variable {k : Type*} [Field k] {S : BlockSchedule k}
variable (B : S.Templates) {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)

/-- The refresh coefficient in (7.3) uses only the initial degree, graph
degree and common Poincaré bound. -/
noncomputable def refreshProcedure :
    Procedure R S.portExponent (S.degreeExponent 0) S.portExponent 1
      (refreshMultiplier S.baseDegree (2 ^ S.expanderExponent) S.poincare) := by
  let hdH := Nat.two_pow_pos S.expanderExponent
  let conn := (S.port_bound.connected_and_pos S.port_order).1
  let hd := S.degree_bounds.2
  let hk := (B.solution_iff f).mp hf |>.2
  let g (n : ℕ) (X : State S.portExponent (S.portExponent + n)) :=
    dyadicRefreshPass X S.graph hdH conn B.refresh S.port_order hd (f ∘ Sum.inr) hk
  have hgain : 0 ≤ refreshMultiplier S.baseDegree (2 ^ S.expanderExponent) S.poincare := by
    change 0 ≤ (S.baseDegree : ℝ) + 2 * (S.portComparison + 1)
    positivity [S.portComparison_pos]
  refine Procedure.ofPass (κ := 1) one_pos hgain (le_max_left 0 B.refresh.energyConstant)
    g ?_ ?_
  · intro n X i
    rw [one_mul]
    exact (dyadicRefreshNext_positions X S.graph hdH conn B.refresh S.port_order hd i).symm
  · intro n X i
    have h := dyadicRefreshNext_energy X S.graph hdH conn B.refresh S.port_order hd
      (show 0 ≤ S.portComparison + 1 by linarith [S.portComparison_pos]) i
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right 0 _)
      (sq_nonneg (X.positions : ℝ))) _)

/-- The additive bound precedes the assignment of the parameter values. -/
@[simp] theorem refreshProcedure_error :
    (B.refreshProcedure f hf).error = max 0 B.refresh.energyConstant := rfl

end Compression.BlockSchedule.Templates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RefreshProcedureRecords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Uniform count and growth constant for the refresh in this schedule. -/
noncomputable def refreshRecordConstant : ℕ :=
  max (refreshExtraCount S.portExponent (2 ^ S.expanderExponent) +
    1 * (2 * 2 ^ S.portExponent) + 2 * 2 ^ S.degreeExponent 0 + 1)
    (refreshLengthConstant S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos S.port_order).1
      B.refresh + 1)

end Compression.BlockSchedule.Templates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStateOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The output state of a selected shrinking layout

The surviving output is already a directed regular lift over the old base
and the tag field. Its subdivisions supply the widths of the new numbered
arcs, including the zero widths on cyclic padding arcs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.State

open PackingData SurvivingSlots ShrinkEnergy

variable {a b g pad : ℕ} (X : State a (packingLaneBits a g))
variable (layout : Bool) (subdiv : Fin 4 → ℕ)
variable (width : X.packingData.Motif → Fin 4 → ℕ)
variable {next : Equiv.Perm (X.Base × BitWord (packingTagBits (2 ^ a)))}
variable (I : X.packingData.ShrinkIndex layout subdiv next (2 ^ b) pad)

/-- Every list of motif choices packs the input sites by the same factor K. -/
theorem shrinkOutputState_positions :
    X.positions = (2 ^ (2 * 2 ^ a + 1) * 2 ^ a) *
      (X.shrinkOutputState layout subdiv width I).positions := by
  refine (packing_position_count X.Base a g).trans ?_
  congr 1
  exact Fintype.card_congr (Equiv.prodAssoc _ _ _).symm

/-- The energy on genuine motif slots equals the full state energy, since
the zero-width padding has zero charge. -/
theorem shrinkOutputState_energy :
    (X.shrinkOutputState layout subdiv width I).energy =
      ∑ i : Id X.packingData.Motif subdiv,
        (splitWidth (width i.2.1 i.1) (subdiv i.1) i.2.2 : ℝ) ^ 2 /
          equalArcMass (Site X.Base (BitWord (packingTagBits (2 ^ a))) (BitWord g)) (2 ^ b) := by
  let Y := X.shrinkOutputState layout subdiv width I
  have hpos : Y.positions =
      Fintype.card (Site X.Base (BitWord (packingTagBits (2 ^ a))) (BitWord g)) :=
    Fintype.card_congr (Equiv.prodAssoc _ _ _)
  let p := equalArcMass (Site X.Base (BitWord (packingTagBits (2 ^ a))) (BitWord g)) (2 ^ b)
  let charge (n : ℕ) := (n : ℝ) ^ 2 / p
  let e : ((Y.Base × Fin (2 ^ b)) × BitWord g) ≃ (Y.Base × BitWord g) × Fin (2 ^ b) :=
    { toFun := fun p ↦ ((p.1.1, p.2), p.1.2)
      invFun := fun p ↦ ((p.1.1, p.2), p.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  change (∑ e, (Y.width e : ℝ) ^ 2 / (1 / ((Y.positions : ℝ) * (2 ^ b : ℕ)))) = _
  rw [hpos]
  change (∑ e, charge (Y.width e)) = _
  rw [← e.symm.sum_comp (fun e ↦ charge (Y.width e))]
  exact X.packingData.sum_shrinkSlotWidth layout subdiv width I.outgoing
    charge (by simp [charge])

end Compression.State

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkConversion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_coe _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.motifLaneEquiv_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.sourceLane_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_add _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_zero _root_.OAI.Computability.VPVNP.Compression.sourcePosition_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.translateArc_add _root_.OAI.Computability.VPVNP.Compression.translateArc_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Six-party identities on the packed demand words

Section 7.2 applies one fixed instance of Theorem 6.1 to every AB/CD pair.
The independently supplied old half-wire words give the four terminal inputs
of the identity. Its outer index determines the supply widths, while one
shared value per supply edge is summed over inside the selected term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open WireTensor MotifGrid MotifBlocks MotifConversion MotifSelector MotifDemandPadding ShrinkMotif

variable {V H Tag L : Type} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c)
variable (hc : 2 ≤ c) (hd : 0 < d) (number : P.BundleNumbering) (order : P.ThickNumbering)
variable (w : Arc V H Tag L d c → ℕ)

variable {k : Type*} [Field k] {H' : ℝ}
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')
variable {R : Type*} [CommRing R] (κ : (parameterData B).Entry → R)

/-- A matrix entry at each party, over the ring carrying a solution of the
block's fixed equations. -/
noncomputable def shrinkMap (m : P.Motif) (i : P.ShrinkChoice number w B m) (j : Fin 6) :
    HalfBits demandSource demandTarget (P.shrinkDemandWidths number w m) j →
      HalfBits supply.src supply.dst (P.shrinkSupplyWidths number w B m i) j → R :=
  fun x y ↦ evalEntry κ (entry B demandMass_pos (P.shrinkDemandWidths number w m) i.val j x y)

/-- Exact six-party expansion on the old independent half-wire inputs, in
every ring satisfying the same parameter equations. -/
theorem shrinkDemand_identity (hκ : (parameterData B).IsSolution κ) (m : P.Motif)
    (x : ∀ u, (P.oldWireNetwork w).Half u) :
    P.demandCoeff hc hd number order w m x =
      ∑ i : P.ShrinkChoice number w B m,
        ∑ z : (e : Bool × Fin 4) → Word (P.shrinkSupplyWidths number w B m i e),
          ∏ j, P.shrinkMap number w B κ m i j (P.shrinkDemandArg hc hd number order w m x j)
            (edgeAssignment supply.src supply.dst z j) := by
  classical
  let X := P.shrinkDemandArg hc hd number order w m x
  have hw : (wireNetwork (k := R) demandSource demandTarget
      (fun e ↦ Word (P.shrinkDemandWidths number w m e))).coeff X =
      P.demandCoeff hc hd number order w m x := by
    have hab : (X (demandSource false)).1 false rfl = (X (demandTarget false)).2 false rfl ↔
        P.abWord hc hd number order w (P.outgoingWord w x) m =
          P.abWord hc hd number order w (P.incomingWord w x) m :=
      (RAMSerialization.wordBits _).symm.injective.eq_iff
    have hcd : (X (demandSource true)).1 true rfl = (X (demandTarget true)).2 true rfl ↔
        P.cWord w x m = P.dWord w x m := (RAMSerialization.wordBits _).symm.injective.eq_iff
    simp only [wireNetwork, Fintype.prod_bool, hab, hcd, demandCoeff]
    by_cases h : P.cWord w x m = P.dWord w x m <;> simp [h]
  rw [← hw]
  have h := congrFun (identity B κ hκ demandMass_pos supplyMass_pos
    (P.shrinkDemandWidths number w m)) X
  erw [Finset.sum_apply] at h
  refine h.trans ?_
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro i _
  refine (applyLocal_wireNetwork (k := R) supply.src supply.dst
    (fun e ↦ Word (P.shrinkSupplyWidths number w B m i e))
    (P.shrinkMap number w B κ m i) X).trans ?_
  apply Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext z
  simp

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regrouping all six-party matrices at the sites of the shrinking step

For one choice of outer term at every motif, the layout uses one new
numbered wire per surviving subdivision. Each absorbed wire is internal
to a single site. The product of the six-party matrices agrees with the
product of the entries at the new sites for every original assignment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.ShrinkMotif

variable {M V k : Type*} [Fintype M] [DecidableEq V] [CommMonoid k]

/-- Computing a site entry requires precisely its list of resident map occurrences. -/
theorem partyProduct_eq_resident (site : M → Fin 6 → V) (v : V)
    (factor : ∀ m j, v = site m j → k) :
    partyProduct site v factor =
      ∏ z : {p : M × Fin 6 // site p.1 p.2 = v}, factor z.1.1 z.1.2 z.2.symm := by
  let f (z : M × Fin 6) : k := if h : v = site z.1 z.2 then factor z.1 z.2 h else 1
  change (∏ m, ∏ j, f (m,j)) = _
  rw [← Fintype.prod_prod_type f,
    ← Fintype.prod_subtype_mul_prod_subtype (fun z ↦ site z.1 z.2 = v) f]
  have hother (z : {p : M × Fin 6 // ¬ site p.1 p.2 = v}) : f z.1 = 1 :=
    by simp [f,Ne.symm z.2]
  simp only [hother, Finset.prod_const_one, mul_one]
  apply Finset.prod_congr rfl
  intro z _
  simp [f, z.2.symm]

end Compression.ShrinkMotif

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact contraction of the shrinking step

For any list of admissible six-party terms, one common layout minimizes
surviving energy. This determines the placement of every old factor and the
regular lift carrying the surviving payloads. Equation (7.1) sums the placed
kernels on these lifts, with one shared value on each new wire.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open NetworkKernel WireTensor MotifGrid MotifBlocks MotifConversion MotifSelector
open ShrinkMotif ShrinkEnergy

variable {V H Tag L : Type} {d c d' pad : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c)
variable {k : Type*} [Field k] {H' δ : ℝ} (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')
variable {R : Type*} [CommRing R] (κ : (parameterData B).Entry → R)
variable (hκ : (parameterData B).IsSolution κ) (hc : 2 ≤ c) (hd : 0 < d)
variable (number : P.BundleNumbering) (order : P.ThickNumbering) (w : Arc V H Tag L d c → ℕ)
variable (ready : Ready d c d' δ) {next : Equiv.Perm (V × Tag)}
variable (I : ∀ l : Bool, P.ShrinkIndex l (subdivisions d c d') next d' pad)

/-- The complete shrinking kernel, with the actual six-party identities,
padded output arcs, and local contractions of absorbed wire values. -/
noncomputable def shrinkStep : Step R (P.oldWireNetwork w) := by
  let C := P.ShrinkChoice number w B
  let W (m : P.Motif) (i : C m) := P.shrinkSupplyWidths number w B m i
  let X (m : P.Motif) (i : C m) := (e : Bool × Fin 4) → Word (W m i e)
  let l (s : ∀ m, C m) := P.shrinkTermLayout B number w s
  let T (s : ∀ m, C m) := P.shrinkLayout hc hd number order w (l s) (subdivisions d c d')
    (fun m ↦ W m (s m)) (I (l s)) ready.count_pos (fun m ↦ P.shrinkMap number w B κ m (s m))
  refine Step.ofMotifProduct C X (P.demandCoeff hc hd number order w)
    (fun m i z a ↦ ∏ j, P.shrinkMap number w B κ m i j
      (P.shrinkDemandArg hc hd number order w m a j) (edgeAssignment supply.src supply.dst z j))
    (P.oldWireNetwork_coeff hc hd number order w)
    (P.shrinkDemand_identity hc hd number order w B κ hκ)
    T (fun s ↦ P.shrinkAssignmentsEquiv (l s) (subdivisions d c d')
      (fun m ↦ W m (s m)) (I (l s)) ready.count_pos) ?_
  exact fun s x a ↦ P.shrinkLayout_group hc hd number order w (l s) (subdivisions d c d')
    (fun m ↦ W m (s m)) (I (l s)) ready.count_pos (fun m ↦ P.shrinkMap number w B κ m (s m)) x a

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkingSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The shrinking step's slot construction

Lemma C.1 of *VP and VNP differ over every field* for a directed input
slot graph with arbitrary binary displacements. `dyadic_slot_packing`
counts the thick wires, CD demands and placed role incidences on the actual
input. `dyadicSurvivingSlots` constructs the indexed, regularized output
lift. The lane-zero labels preserve parallel edges and subdivisions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open SurvivingSlots PackingData

variable {V : Type*} [Fintype V] [DecidableEq V] {a g : ℕ}
variable (G : LiftedSlots V (2 ^ a) (BitWord (packingLaneBits a g)))

def dyadicSlotIndexing (P : DyadicPackingData V a g)
    (hφ : P.slots.ValidTagOffsets P.tagShift P.offset) (layout : Bool) (subdiv : Fin 4 → ℕ)
    [LinearOrder (Id P.BaseMotif subdiv)] {d' : ℕ}
    (hd' : survivingDegree (2 ^ a) (2 * 2 ^ a + 1) subdiv ≤ d') :=
  let j := packingTagBits (2 ^ a)
  have hd : 0 < 2 ^ a := Nat.two_pow_pos _
  have hc : 2 ≤ 2 * 2 ^ a + 1 := by omega
  have hj : 0 < j := Nat.succ_pos _
  P.regularizedSlotIndexing hc hφ layout subdiv hd' (bitWordFinEquiv j)
    (Nat.one_lt_two_pow hj.ne')

/-- The supplied vertex numbering determines both the greedy scans and the
integer keys for sorting the local incoming and outgoing incidence lists. -/
def orderedDyadicSurvivingSlots {N : ℕ} (vertices : V ≃ Fin N) (layout : Bool)
    (subdiv : Fin 4 → ℕ) {d' : ℕ} (hd' : survivingDegree (2 ^ a) (2 * 2 ^ a + 1) subdiv ≤ d') :=
  let P := orderedDyadicPacking G vertices
  letI := P.slotIdentifierOrder vertices (bitWordFinEquiv (packingTagBits (2 ^ a))) subdiv
  dyadicSlotIndexing P (orderedDyadicPacking_validTags G vertices) layout subdiv hd'

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStatePass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A shrinking pass on a compressor state

Both numberings of each thick bundle are fixed before the local identities
are applied. The term choices then determine the layout and the widths of
the indexed output slots. The resulting state has the output degree and
unconsumed lane length required by the block schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.State

open NetworkKernel MotifBlocks MotifGrid MotifConversion PackingData
open ShrinkMotif ShrinkEnergy SurvivingSlots

variable {a b g : ℕ} {δ factor : ℝ} (X : State a (packingLaneBits a g))

attribute [local instance] OAI.Computability.VPVNP.Compression.State.instDecidableEqBase
/-- Number surviving slots by the mixed-radix keys of the lane-zero IDs. -/
noncomputable def shrinkStateIndex (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ)
    (layout : Bool) :=
  let m := subdivisions (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b)
  orderedDyadicSurvivingSlots X.slots X.baseIndex layout m ready.degree_budget

/-- Concatenate old thick wires in the common binary coordinate order. -/
noncomputable abbrev shrinkOrder :=
  X.packingData.sortedThickNumbering (two_le_packingColors a)

variable {k : Type*} [Field k]
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ)

/-- The next state determined by one entire list of motif selections. -/
noncomputable def shrinkNext (s : X.ShrinkSelection B) : State b g :=
  let p := equalArcMass (Position X.Base (BitWord a) (BitWord (packingTagBits (2 ^ a)))
    (BitWord g) (2 * 2 ^ a + 1)) (2 ^ a)
  let w := X.packingData.termWidths B X.shrinkNumber X.packingWidth s
  let l := chosenLayout p (fun e ↦ (relativeMass e : ℝ)) w
  X.shrinkOutputState l (subdivisions (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b))
    (fun m t ↦ w m l t) (X.shrinkStateIndex ready l)

theorem shrinkNext_positions (s : X.ShrinkSelection B) :
    X.positions = (2 ^ (2 * 2 ^ a + 1) * 2 ^ a) * (X.shrinkNext B ready s).positions :=
  X.shrinkOutputState_positions _ _ _ _

/-- Equation (7.2) in the coordinates retained between compressor substeps. -/
theorem shrinkNext_energy (hδ : δ < 1) (hf : 0 ≤ factor) (s : X.ShrinkSelection B) :
    (X.shrinkNext B ready s).energy ≤
      factor / (2 * (1 - δ)) * X.energy +
      roundingConstant (2 ^ a) (2 ^ b) (pieceCount (2 ^ a) (2 * 2 ^ a + 1))
        factor B.energyConstant (1 - δ) (subdivisions (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b)) *
        (X.positions : ℝ) ^ 2 := by
  unfold shrinkNext
  rw [shrinkOutputState_energy, X.energy_packingWidth, X.positions_packing]
  exact X.packingData.packed_energy_from_terms B X.shrinkNumber X.packingWidth s
    (two_le_packingColors _) (Nat.two_pow_pos _) ready hδ hf

variable {R : Type*} [CommRing R] (κ : (parameterData B).Entry → R)
variable (hκ : (parameterData B).IsSolution κ)

/-- The exact shrinking identity on a compressor state. Every term carries
its own subsequent state with the prescribed output degree and remaining lane. -/
noncomputable def shrinkStatePass (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ) :
    StatePass R X b g where
  step := X.reindexPackingStep (X.packingData.shrinkStep B κ hκ (two_le_packingColors a)
    (Nat.two_pow_pos a) X.shrinkNumber
    X.shrinkOrder X.packingWidth ready (X.shrinkStateIndex ready))
  next := X.shrinkNext B ready
  output_eq _ := rfl

theorem shrinkStatePass_positions (s : X.ShrinkSelection B) :
    X.positions = (2 ^ (2 * 2 ^ a + 1) * 2 ^ a) *
      ((X.shrinkStatePass B κ hκ ready).next s).positions := X.shrinkNext_positions B ready s

theorem shrinkStatePass_energy (hδ : δ < 1) (hf : 0 ≤ factor) (s : X.ShrinkSelection B) :
    ((X.shrinkStatePass B κ hκ ready).next s).energy ≤
      factor / (2 * (1 - δ)) * X.energy +
      roundingConstant (2 ^ a) (2 ^ b) (pieceCount (2 ^ a) (2 * 2 ^ a + 1))
        factor B.energyConstant (1 - δ) (subdivisions (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b)) *
        (X.positions : ℝ) ^ 2 := X.shrinkNext_energy B ready hδ hf s

end Compression.State

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkProcedure
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.Procedure.error_reindex _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running a shrinking template at one scheduled degree

The template and scheduled degrees are fixed before the coefficient ring,
its parameter assignment, the network and the number of remaining lanes.
The exact shrinking pass has the position divisor and energy multiplier
required to compose one block of Theorem 7.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

theorem packingLaneBits_add (a g : ℕ) : packingLaneBits a 0 + g = packingLaneBits a g := by
  simp [packingLaneBits, Nat.add_assoc]

namespace BlockSchedule.Templates

open MotifConversion PackingData ShrinkEnergy ShrinkMotif

variable {k : Type*} [Field k] {S : BlockSchedule k}
variable (B : S.Templates) {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable (i : Fin S.steps)

/-- The additive coefficient for this degree transition, before choosing
any solution of the fixed scalar equations. -/
noncomputable def shrinkRoundingError : ℝ :=
  let d := 2 ^ S.degreeExponent i.castSucc
  let d' := 2 ^ S.degreeExponent i.succ
  let c := 2 * d + 1
  max 0 (roundingConstant d d' (pieceCount d c) shrinkComparison B.shrink.energyConstant
    (1 - shrinkLoss) (subdivisions d c d'))

/-- The actual pass at any input lane length equal to the scheduled one. -/
noncomputable def shrinkPassAt {g n : ℕ} (h : n = packingLaneBits (S.degreeExponent i.castSucc) g)
    (X : State (S.degreeExponent i.castSucc) n) : StatePass R X (S.degreeExponent i.succ) g := by
  subst n
  exact X.shrinkStatePass B.shrink (f ∘ Sum.inl) ((B.solution_iff f).mp hf).1 (S.shrink i)

theorem shrinkPassAt_positions {g n : ℕ} (h : n = packingLaneBits (S.degreeExponent i.castSucc) g)
    (X : State (S.degreeExponent i.castSucc) n) (z : (B.shrinkPassAt f hf i h X).step.Choice) :
    X.positions = packingFactor (S.degreeExponent i.castSucc) *
      ((B.shrinkPassAt f hf i h X).next z).positions := by
  subst n
  exact X.shrinkStatePass_positions B.shrink (S.shrink i) (f ∘ Sum.inl)
    ((B.solution_iff f).mp hf).1 z

theorem shrinkPassAt_energy {g n : ℕ} (h : n = packingLaneBits (S.degreeExponent i.castSucc) g)
    (X : State (S.degreeExponent i.castSucc) n) (z : (B.shrinkPassAt f hf i h X).step.Choice) :
    ((B.shrinkPassAt f hf i h X).next z).energy ≤
      shrinkMultiplier * X.energy + B.shrinkRoundingError i * (X.positions : ℝ) ^ 2 := by
  subst n
  have hz := X.shrinkStatePass_energy B.shrink (S.shrink i) (f ∘ Sum.inl)
    ((B.solution_iff f).mp hf).1 shrink_constants.2.2.1 (by norm_num [shrinkComparison]) z
  exact hz.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right 0 _)
    (sq_nonneg (X.positions : ℝ))) _)

/-- An elementary scheduled shrinking procedure with the exact six-party
expansion in every term and the bounds of (7.2). -/
noncomputable def shrinkProcedure :
    Procedure R (S.degreeExponent i.castSucc) (S.degreeExponent i.succ)
      (packingLaneBits (S.degreeExponent i.castSucc) 0)
      (packingFactor (S.degreeExponent i.castSucc))
      shrinkMultiplier :=
  Procedure.ofPass (by unfold packingFactor; positivity) shrink_constants.2.2.2.2.2.1.le
    (le_max_left 0 _) (fun g X ↦ B.shrinkPassAt f hf i (packingLaneBits_add _ g) X)
    (fun g X ↦ B.shrinkPassAt_positions f hf i (packingLaneBits_add _ g) X)
    (fun g X ↦ B.shrinkPassAt_energy f hf i (packingLaneBits_add _ g) X)

/-- The same additive error works over every ring and for every solution. -/
@[simp] theorem shrinkProcedure_error : (B.shrinkProcedure f hf i).error =
    B.shrinkRoundingError i := rfl

end BlockSchedule.Templates
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkFieldBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- If the conversion index bound is `A`, the supply payload and its selector
list together have width at most `A * (1 + selectorBits) * (W + 1)`. -/
noncomputable def fieldFactor : ℕ :=
  (linear_index_bound B supplyMass_pos).choose * (1 + B.selectorBits)

end ShrinkMotif

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStateHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The fixed per-substep history growth factor. `K` counts old positions
and `r = dQ` counts occurrences of each packed role. -/
noncomputable def shrinkHistoryFactor (a b : ℕ) : ℕ :=
  let d := 2 ^ a
  let c := 2 * d + 1
  let K := 2 ^ c * d
  let r := d * pieceCount d c
  let D := 1 + 6 * r + 4 * r + (6 * r) * 10
  max (D + K * (2 * d) + 2 * 2 ^ b + K) (max 1 (fieldFactor B) + 1)

end Compression.State

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_IteratedCompression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Execute the fixed shrinking degrees followed by the expander refresh. -/
noncomputable def procedure : Procedure R (S.degreeExponent 0) (S.degreeExponent 0)
    S.laneBits S.positionFactor
    (refreshMultiplier S.baseDegree (2 ^ S.expanderExponent) S.poincare *
      shrinkMultiplier ^ S.steps) :=
  S.assembleBlock (B.shrinkProcedure f hf) (B.refreshProcedure f hf)

/-- Uniform bound on each substep's records at a single vertex. -/
noncomputable def recordLimit : ℕ :=
  max 1 (max (Finset.univ.sup fun i : Fin S.steps =>
    State.shrinkHistoryFactor B.shrink (S.degreeExponent i.castSucc) (S.degreeExponent i.succ))
      B.refreshRecordConstant)

/-- `T` complete blocks on an input with any sufficient number of lane coordinates. -/
noncomputable def execute {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n)
    (X : State (S.degreeExponent 0) n) :
    StateExecution R (S.degreeExponent 0) (n - T * S.laneBits) X :=
  (B.procedure f hf).repeatWithLanes T n h X

end BlockSchedule.Templates

open SpectralGeometry

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMSortCompareCost
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word program for one sorting comparison

The fixed five-word format is ordered first by address, then by the
initialization flag, start cost and probe ordinal. Ties are broken by kind
and value. Empty records follow every occupied record. The comparator below
uses only fixed-offset reads, word constants, comparisons and conditional
selection. Each expression node costs one elementary operation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMMemory RAMSerialization

namespace WordCompare

def tag : Kind → ℕ
  | .init => 1
  | .read => 2
  | .write => 3

/-- Word values of the paper's physical record, viewed as naturals. -/
def slotWords {w : ℕ} (s : OrderedSlot (Word w)) : Fin 5 → ℕ :=
  match s.record with
  | none => fun _ ↦ 0
  | some r => ![tag r.kind, r.address, r.value.val, r.startCost, r.ordinal]

end WordCompare

/-- Result and elementary word count of the fixed comparator. Natural field
values represent one word for every slot supplied by the word-format parser. -/
def compareSlots {w : ℕ} (s t : OrderedSlot (Word w)) : Bool × ℕ :=
  (decide (WordCompare.program.eval (WordCompare.inputs (WordCompare.slotWords s)
    (WordCompare.slotWords t)) ≠ 0), WordCompare.program.steps)

@[simp] theorem compareSlots_steps {w : ℕ} (s t : OrderedSlot (Word w)) :
    (compareSlots s t).2 = 66 := rfl

end RAMSort

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_NetworkMonomials
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The monomials of an expanded contraction

In equation (12.2) of *VP and VNP differ over every field*, each path records
the old half-wire indices, a local witness for each kernel entry, and an
accepting path at each original site. Products add parameter exponents.
The choice sets are specified independently of the parameter values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

open Diagonal

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}

open scoped Classical in
/-- Expand the hidden sums over absorbed fields in the local layout kernel.
The local entry witnesses include the syntactic map-entry checks and their
monomials. -/
noncomputable def Layout.kernelWitness {N : Network} (L : Layout A N)
    (W : ∀ v a h z, MonomialWitness κ (L.entry v a h z))
    (v : L.output.Site) (a : Placed L.place N.Half v) (z : L.output.Half v) :
    MonomialWitness κ (L.term.kernel v a z) :=
  MonomialWitness.sum (fun h ↦ W v a h z)

open scoped Classical in
/-- Expand a single new vertex factor. Its choice records the old half-wires
and witnesses only at old sites assigned to this vertex, together with the
chosen witness for the new local kernel. -/
noncomputable def Term.pushWitness {N : Network} (t : Term A N) (F : Factors A N)
    (W : ∀ u b, MonomialWitness κ (F u b))
    (K : ∀ v a z, MonomialWitness κ (t.kernel v a z)) (v : t.output.Site) (z : t.output.Half v) :
    MonomialWitness κ (t.push F v z) := by
  refine MonomialWitness.sum (fun a ↦ MonomialWitness.mul ?_ (K v a z))
  have eqn : t.placedProduct F v a =
      ∏ u : {u // v = t.place u}, F u.val (a u.val u.prop) :=
    Finset.prod_congr_set {u | v = t.place u} _ _
      (fun u h ↦ dite_eq_left h) (fun u h ↦ dite_eq_right h)
  exact (MonomialWitness.prod
      (fun (u : {u // v = t.place u}) ↦ W u.val (a u.val u.prop))).changeValue eqn.symm

open scoped Classical in
/-- Unpack a local history node into its hidden old indices, the independent
children assigned to this vertex, and its own kernel witness. -/
def Term.pushChoice {N : Network} (t : Term A N) (F : Factors A N)
    (W : ∀ u b, MonomialWitness κ (F u b)) (K : ∀ v a z, MonomialWitness κ (t.kernel v a z))
    (v : t.output.Site) (z : t.output.Half v) :
    (t.pushWitness F W K v z).Choice ≃
      (a : Placed t.place N.Half v) ×
        ((u : {u // v = t.place u}) → (W u.val (a u.val u.prop)).Choice) × (K v a z).Choice :=
  Equiv.refl _

open scoped Classical in
/-- Exponents at a local history node accumulate over precisely its own
children and its kernel entry. -/
@[simp] theorem Term.pushChoice_exponents {N : Network} (t : Term A N) (F : Factors A N)
    (W : ∀ u b, MonomialWitness κ (F u b)) (K : ∀ v a z, MonomialWitness κ (t.kernel v a z))
    (v : t.output.Site) (z : t.output.Half v) (a : Placed t.place N.Half v)
    (children : (u : {u // v = t.place u}) → (W u.val (a u.val u.prop)).Choice)
    (own : (K v a z).Choice) (l : Label) :
    (t.pushWitness F W K v z).exponents ((t.pushChoice F W K v z).symm ⟨a, children, own⟩) l =
      (∑ u, (W u.val (a u.val u.prop)).exponents (children u) l) + (K v a z).exponents own l := rfl

namespace History

/-- Finite local witnesses for every kernel that occurs in this history.
A branch can have different sites, hidden fields and templates. -/
def KernelWitnesses {N : Network} (κ : Label → A) : History A N → Type 1
  | .stop => PUnit
  | .branch s tail =>
    (∀ i v a z, MonomialWitness κ ((s.term i).kernel v a z)) ×
      ((i : s.Choice) → (tail i).KernelWitnesses κ)

/-- Complete finite witnesses for a network contraction. First select all
terms along the branch. After choosing one common value for each final edge,
each final site expands its own local history independently. -/
noncomputable def expandedWitness {N : Network} (H : History A N) (K : H.KernelWitnesses κ)
    (F : Factors A N) (W : ∀ u b, MonomialWitness κ (F u b)) :
    MonomialWitness κ (contract N F) := by
  classical
  induction H with
  | @stop N =>
    exact (MonomialWitness.sum (fun z ↦ MonomialWitness.prod
      (fun u ↦ W u (WireTensor.edgeAssignment N.src N.dst z u)))).changeValue
        (contract_edgeSum N F).symm
  | @branch N s tail ih =>
    exact (MonomialWitness.sum (fun i ↦ ih i (K.2 i) ((s.term i).push F)
      ((s.term i).pushWitness F W (K.1 i)))).changeValue (s.contract_eq_sum F).symm

open scoped Classical in
/-- At a terminal branch choose the final edge payloads once, and one local
history at each final vertex. -/
def stopChoice {N : Network} (K : (stop (k := A) (N := N)).KernelWitnesses κ)
    (F : Factors A N) (W : ∀ u b, MonomialWitness κ (F u b)) :
    (stop.expandedWitness K F W).Choice ≃ (z : (e : N.Edge) → N.Payload e) ×
      ((v : N.Site) → (W v (WireTensor.edgeAssignment N.src N.dst z v)).Choice) :=
  Equiv.refl _

open scoped Classical in
@[simp] theorem stopChoice_exponents {N : Network} (K : (stop (k := A) (N := N)).KernelWitnesses κ)
    (F : Factors A N) (W : ∀ u b, MonomialWitness κ (F u b)) (z : (e : N.Edge) → N.Payload e)
    (p : (v : N.Site) → (W v (WireTensor.edgeAssignment N.src N.dst z v)).Choice) (l : Label) :
    (stop.expandedWitness K F W).exponents ((stopChoice K F W).symm ⟨z, p⟩) l =
      ∑ v, (W v (WireTensor.edgeAssignment N.src N.dst z v)).exponents (p v) l := rfl

/-- At a branch, the selector chooses the new network and the rest of the
choice belongs to that network's continuation. -/
def branchChoice {N : Network} (s : Step A N) (tail : ∀ i, History A (s.term i).output)
    (K : (branch s tail).KernelWitnesses κ) (F : Factors A N)
    (W : ∀ u b, MonomialWitness κ (F u b)) :
    ((branch s tail).expandedWitness K F W).Choice ≃
      (i : s.Choice) × ((tail i).expandedWitness (K.2 i) ((s.term i).push F)
        ((s.term i).pushWitness F W (K.1 i))).Choice :=
  Equiv.refl _

@[simp] theorem branchChoice_exponents {N : Network} (s : Step A N)
    (tail : ∀ i, History A (s.term i).output)
    (K : (branch s tail).KernelWitnesses κ) (F : Factors A N) (W : ∀ u b, MonomialWitness κ (F u b))
    (i : s.Choice) (p : ((tail i).expandedWitness (K.2 i) ((s.term i).push F)
      ((s.term i).pushWitness F W (K.1 i))).Choice) (l : Label) :
    ((branch s tail).expandedWitness K F W).exponents ((branchChoice s tail K F W).symm ⟨i, p⟩) l =
      ((tail i).expandedWitness (K.2 i) ((s.term i).push F)
        ((s.term i).pushWitness F W (K.1 i))).exponents p l :=
  rfl

end History

end NetworkKernel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionMonomialHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter labels through a compressor execution

All substeps of Section 7.4 use the same two sets of template labels. A
shrinking entry uses the first alphabet and a refresh entry the second.
The actual branch-dependent composition of passes preserves the witnesses
of every kernel, including through all repetitions of the fixed block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel.MonomialWitness

open Diagonal

variable {L M : Type} [Fintype L] [Fintype M] {A : Type*} [CommRing A] {x : A}

/-- Include the labels of a shrinking map in the common template alphabet. -/
def left (κ : L ⊕ M → A) (W : MonomialWitness (κ ∘ Sum.inl) x) : MonomialWitness κ x where
  Choice := W.Choice
  choiceFintype := W.choiceFintype
  exponents p := Sum.elim (W.exponents p) (fun _ ↦ 0)
  evaluates := by simpa [labelMonomial, Fintype.prod_sum_type, Function.comp_def] using W.evaluates

/-- Include the labels of a refresh map in the common template alphabet. -/
def right (κ : L ⊕ M → A) (W : MonomialWitness (κ ∘ Sum.inr) x) : MonomialWitness κ x where
  Choice := W.Choice
  choiceFintype := W.choiceFintype
  exponents p := Sum.elim (fun _ ↦ 0) (W.exponents p)
  evaluates := by simpa [labelMonomial, Fintype.prod_sum_type, Function.comp_def] using W.evaluates

end NetworkKernel.MonomialWitness

namespace Compression

open NetworkKernel

variable {R : Type*} [CommRing R] {Label : Type} [Fintype Label] {κ : Label → R}
variable {a b n g : ℕ} {X : State a g}

/-- Local entry witnesses for every kernel of a pass. -/
abbrev StatePass.MapWitnesses (p : StatePass R X b n) (κ : Label → R) :=
  ∀ i v old new, MonomialWitness κ ((p.step.term i).kernel v old new)

namespace StateExecution

/-- Witnesses along exactly the nodes reached by the chosen terms. -/
def MapWitnesses {a g : ℕ} {X : State a g} (κ : Label → R) : StateExecution R b n X → Type 1
  | .done _ => PUnit
  | .more p tail => p.MapWitnesses κ × ((i : p.step.Choice) → (tail i).MapWitnesses κ)

/-- Branch-dependent continuation uses the witnesses of both component
executions, without adding choices at their join. -/
def bindWitnesses {b' n' : ℕ} {a g : ℕ} {X : State a g} (E : StateExecution R b n X) :
    (f : (z : E.Choices) → StateExecution R b' n' (E.finalState z)) → E.MapWitnesses κ →
      ((z : E.Choices) → (f z).MapWitnesses κ) → (E.bind f).MapWitnesses κ :=
  match E with
  | .done _ => fun _ _ after ↦ after ()
  | .more _ tail => fun f W after ↦ ⟨W.1, fun i ↦ (tail i).bindWitnesses
      (fun z ↦ f ⟨i,z⟩) (W.2 i) (fun z ↦ after ⟨i,z⟩)⟩

end StateExecution

namespace Procedure

variable {l p : ℕ} {μ : ℝ}

/-- A choice of local map witnesses for every input to a fixed procedure. -/
abbrev MapWitnesses (P : Procedure R a b l p μ) (κ : Label → R) :=
  ∀ g n h X, (P.run g n h X).MapWitnesses κ

namespace MapWitnesses

/-- The empty collection of local map-entry witnesses for the identity procedure, whose
execution ends at its input state. -/
def id (a : ℕ) (κ : Label → R) : (Procedure.id R a).MapWitnesses κ := by
  intro g n h X
  have hg : n = g := h.trans (Nat.zero_add g)
  subst g
  exact PUnit.unit

/-- Lift witnesses for every local map entry of a pass to the one-step procedure built from
that pass. -/
def ofPass {C : ℝ} (hp : 0 < p) (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (f : ∀ g (X : State a (l + g)), StatePass R X b g)
    (hcount : ∀ g X (i : (f g X).step.Choice), X.positions = p * ((f g X).next i).positions)
    (henergy : ∀ g X (i : (f g X).step.Choice),
      ((f g X).next i).energy ≤ μ * X.energy + C * (X.positions : ℝ) ^ 2)
    (W : ∀ g X, (f g X).MapWitnesses κ) :
        (Procedure.ofPass hp hμ hC f hcount henergy).MapWitnesses κ := by
  intro g n h X
  subst n
  exact ⟨W g X, fun _ ↦ PUnit.unit⟩

/-- Combine the first procedure's map-entry witnesses with those of the second procedure at the
final state of each first-stage branch. -/
def seq {c l' p' : ℕ} {ν : ℝ} {P : Procedure R a b l p μ} {Q : Procedure R b c l' p' ν}
    (W : P.MapWitnesses κ) (W' : Q.MapWitnesses κ) : (P.seq Q).MapWitnesses κ :=
  fun g n h X ↦
    let E := P.run (l' + g) n (h.trans (Nat.add_assoc l l' g)) X
    E.bindWitnesses (fun z ↦ Q.run g (l' + g) rfl (E.finalState z))
      (W _ _ _ X) (fun z ↦ W' _ _ _ (E.finalState z))

/-- Transport local map-entry witnesses along equalities of the procedure's degree, lane,
packing and energy parameters. -/
def reindex {a' b' l' p' : ℕ} {μ' : ℝ} {P : Procedure R a b l p μ} (W : P.MapWitnesses κ)
    {ha : a = a'} {hb : b = b'} {hl : l = l'} {hp : p = p'} {hμ : μ = μ'} :
    (P.reindex ha hb hl hp hμ).MapWitnesses κ := by
  subst a' b' l' p' μ'
  exact W

end MapWitnesses

/-- Repeating the block uses the original two label sets at every iteration. -/
def repeatWitnesses {P : Procedure R a a l p μ} (W : P.MapWitnesses κ) (g : ℕ) :
    (T n : ℕ) → (h : n = T * l + g) → (X : State a n) → (P.repeatExecution g T n h X).MapWitnesses κ
  | 0, n, h, X => MapWitnesses.id a κ g n (by simpa using h) X
  | t + 1, n, h, X =>
    let E := P.run (t * l + g) n (by rw [h, Nat.succ_mul]; omega) X
    E.bindWitnesses (fun z ↦ P.repeatExecution g t (t * l + g) rfl (E.finalState z))
      (W _ _ _ X) (fun z ↦ repeatWitnesses W g t _ rfl (E.finalState z))

end Procedure

namespace BlockSchedule

variable {k : Type*} [Field k] (S : BlockSchedule k)

noncomputable def prefixWitnesses (shrink : S.ShrinkProcedures R)
    (W : ∀ i : Fin S.steps, (shrink i).MapWitnesses κ) (j : ℕ) (hj : j ≤ S.steps) :
    (S.shrinkPrefix shrink j hj).MapWitnesses κ :=
  match j with
  | 0 => by
    rw [shrinkPrefix]
    exact (Procedure.MapWitnesses.id _ κ).reindex
  | j + 1 => by
    rw [shrinkPrefix]
    exact ((prefixWitnesses shrink W j (by omega)).seq (W ⟨j, hj⟩).reindex).reindex

/-- Preserve the concrete per-pass witnesses in the complete scheduled block. -/
noncomputable def assembleBlockWitnesses (shrink : S.ShrinkProcedures R)
    (refresh : S.RefreshProcedure R)
    (W : ∀ i : Fin S.steps, (shrink i).MapWitnesses κ) (W' : refresh.MapWitnesses κ) :
    (S.assembleBlock shrink refresh).MapWitnesses κ := by
  unfold assembleBlock
  exact ((S.prefixWitnesses shrink W S.steps le_rfl).reindex.seq W').reindex

end BlockSchedule
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifEntryWitness
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Monomial witnesses for fixed-motif entries

The successful entry of a local conversion map reads one parameter label
for every repeated base block. Its exponent vector counts these labels
with multiplicity. A failed entry has an empty choice type.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifConversion

open Diagonal NetworkKernel
open scoped Classical

variable {Label : Type} [Fintype Label] {A : Type*} [CommRing A] {u : ℕ}

/-- A successful entry has one witness, including when its specialized
coefficient is zero. All witness data are determined by the label list. -/
noncomputable def entryWitness (κ : Label → A) (idx : Option (Fin u → Label)) :
    MonomialWitness κ (evalEntry κ idx) :=
  match idx with
  | none => (MonomialWitness.paths κ Empty).changeValue (by simp [evalEntry])
  | some t => (MonomialWitness.oneMonomial κ (entryMultiplicity t)).changeValue
      (labelMonomial_entryMultiplicity κ t)

@[simp] theorem entryWitness_some_exponents (κ : Label → A) (t : Fin u → Label)
    (c : (entryWitness κ (some t)).Choice) (l : Label) :
    (entryWitness κ (some t)).exponents c l = entryMultiplicity t l := rfl

end MotifConversion

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshEntries
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar entries in an actual degree-refresh branch

After the old and new incident indices have been fixed, the port first
tests its two diagonal ties. Passing these tests leaves the single
parameter list of the selected motif entry. The description uses only
the wire indices, and its polynomial can be evaluated at any solution
of the fixed equations.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

open MotifGrid MotifBlocks MotifConversion SpectralGeometry NetworkKernel WireTensor DegreeRefresh

variable {k : Type*} [Field k] {D dH d₀ : ℕ} {K K' : ℝ}
  {V E L : Type} [Fintype V] [Fintype E] [Fintype L] [AddCommGroup E] [AddCommGroup L]
  (G : LiftedSlots V D (E × L)) (port : E ≃ Fin D) (w : (V × Fin D) × (E × L) → ℕ)
  (P : RegularArcGraph (Fin D) dH) (hdH : 0 < dH) (hconn : (arcSupportGraph P.multiplicity).Connected)
  (F : FixedBlock k tieSource tieTarget (expanderSupply P hdH hconn)
    (realWidths tieMass) (realWidths (expanderMass d₀)) K K')
  (hD : 1 < D) (hd : dH + 1 ≤ d₀) (c : BlockChoices G port w P hdH hconn F)

/-- The output network and its half-wires depend only on the branch's selected widths. -/
noncomputable abbrev expanderBranchGraph :=
  actualWireGraph (degreeRefresh G P.toSlotGraph hD hd)
    (actualWidths hd port w (blockSupplyWidths G port w P hdH hconn F c))

omit [Fintype V] [Fintype E] [Fintype L] [AddCommGroup E] [AddCommGroup L] in
theorem promoted_original (p : (V × L) × Fin D) :
    promotedSites p = refreshPositions port (originalSites port p) := by
  simp [promotedSites, originalSites, refreshPositions]

/-- The common scalar indices for one local kernel, after checking the two
diagonal segment equalities. The site is given in block and port coordinates. -/
noncomputable def refreshEntryIndices (p : (V × L) × Fin D)
    (a : Placed (refreshPositions port) (actualWireGraph G w).Half (promotedSites p))
    (z : (expanderBranchGraph G port w P hdH hconn F hD hd c).Half (promotedSites p)) :
    Option (Fin (repetitions F (blockDemandWidths G port w p.1)) → (parameterData F).Entry) := by
  let t := oldPortMatching G port
  let widths := groupedWidths port w
  let dst := bundleTarget G
  let n := blockSupplyWidths G port w P hdH hconn F c
  let A := fun s e ↦ Fin (2 ^ n s e)
  let old := originalIso G port w
  let new := promotedIso G port w P.toSlotGraph hD hd A n (fun s e ↦ (wordIndex (n s e)).symm)
  let x := old.pullHalf p (a (originalSites port p) (promoted_original port p))
  let u := new.pullHalf p z
  let seg := incidentPortSegments t dst (oldPortMatching_bundle G port) widths p
    (u.1 (.inl p) rfl) (u.2 (.inl (dst.symm p)) (dst.apply_symm_apply p).symm)
  let y := supplyHalf (R := ℤ) dst widths Prod.fst (fun e ↦ (P.reverse e).1) A (d₀ - (dH + 1)) p u
  exact if x.1 ((p.1,p.2),p.2) rfl = seg.1 p.2 ∧
      seg.2 p.2 = incomingHalf (R := ℤ) t widths p.1 p.2 p.2 x then
    entry F (fun _ ↦ zero_lt_one) (blockDemandWidths G port w p.1) (c p.1).val p.2
      (portInput (R := ℤ) t widths p.1 p.2 x seg) y
  else none

theorem eval_checked {Label A : Type*} [CommRing A] {m : ℕ}
    (κ : Label → A) (indices : Option (Fin m → Label)) (a b : Prop) [Decidable a] [Decidable b] :
    (if a then 1 else 0) * (if b then 1 else 0) * evalEntry κ indices =
      evalEntry κ (if a ∧ b then indices else none) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb, evalEntry]

/-- Reading the common indices and multiplying the selected scalars gives
the actual kernel coefficient over any ring satisfying the equations. -/
theorem refreshEntryIndices_spec (p : (V × L) × Fin D)
    (a : Placed (refreshPositions port) (actualWireGraph G w).Half (promotedSites p))
    (z : (expanderBranchGraph G port w P hdH hconn F hD hd c).Half (promotedSites p))
    {R : Type*} [CommRing R] (κ : (parameterData F).Entry → R) (hκ : (parameterData F).IsSolution κ) :
    ((expanderRefreshStep G port w P hdH hconn F κ hκ hD hd).term c).kernel (promotedSites p) a z =
      evalEntry κ (refreshEntryIndices G port w P hdH hconn F hD hd c p a z) := by
  simp only [expanderRefreshStep, actualRefreshStep, Step.reindex, Term.reindex, promotedIso,
    refreshStep, refreshTerm, refreshFactor, portDiagonal,
    segmentTest, refreshEntryIndices]
  erw [Equiv.piCongrLeft_apply_apply]
  rw [eval_checked]
  congr 1
  apply ite_congr <;> intros <;> rfl

/-- A kernel entry witness at an actual port. A failed list has no witnesses,
and a successful list gives one witness independently of the scalar values. -/
noncomputable def expanderKernelWitness {R : Type*} [CommRing R]
    [Fintype (parameterData F).Entry] (κ : (parameterData F).Entry → R)
    (hκ : (parameterData F).IsSolution κ) (v : (V × Fin D) × L)
    (a : Placed (refreshPositions port) (actualWireGraph G w).Half v)
    (z : (expanderBranchGraph G port w P hdH hconn F hD hd c).Half v) :
    MonomialWitness κ (((expanderRefreshStep G port w P hdH hconn F κ hκ hD hd).term c).kernel v a z) :=
  let p := promotedSites.symm v
  (entryWitness κ (refreshEntryIndices G port w P hdH hconn F hD hd c p a z)).changeValue
    (refreshEntryIndices_spec G port w P hdH hconn F hD hd c p a z κ hκ).symm

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_NetworkMonomialIso
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reindexing local kernel witnesses

The coordinate change on the input and output of a tensor substitution
transports the arguments of each local map. Its successful checks, choices
and parameter exponents remain the ones attached to the original map.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}
variable {N M P : Network}

/-- Transport witnesses for every local kernel entry of one placed term. -/
noncomputable def Term.reindexWitness (t : Term A N)
    (W : ∀ v a z, MonomialWitness κ (t.kernel v a z))
    (input : N.Iso M) (output : t.output.Iso P) :
    ∀ v a z, MonomialWitness κ ((t.reindex input output).kernel v a z) := by
  dsimp only [Term.reindex]
  refine (Equiv.piCongrLeft _ output.site) ?_
  intro v a z
  rw [Equiv.piCongrLeft_apply_apply]
  exact W v _ _

/-- A step written in new input coordinates carries the same finite
witnesses for every selected output term and local kernel. -/
noncomputable def Step.reindexInputWitness (s : Step A N) (input : N.Iso M)
    (W : ∀ i v a z, MonomialWitness κ ((s.term i).kernel v a z)) :
    ∀ i v a z, MonomialWitness κ (((s.reindexInput input).term i).kernel v a z) :=
  fun i ↦ (s.term i).reindexWitness (W i) input (Network.Iso.refl _)

end NetworkKernel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RefreshMonomialWitness
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar witnesses on the dyadic refresh pass

Splitting the old lane into port and remaining lane coordinates reindexes the
arguments of the two diagonal ties and the motif matrix entry at each port.
The accepting entry contributes its list of template labels to the pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Refresh

open NetworkKernel SpectralGeometry DegreeRefresh MotifConversion

variable {a g a₀ dH : ℕ} {k : Type*} [Field k] {K K' : ℝ}
variable (X : State a (a + g)) (P : RegularArcGraph (Fin (2 ^ a)) dH) (hdH : 0 < dH)
  (hconn : (arcSupportGraph P.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply P hdH hconn) (2 ^ a₀) K K')
  (hD : 1 < 2 ^ a) (hd : dH + 1 ≤ 2 ^ a₀)
variable {R : Type*} [CommRing R] (κ : (parameterData F).Entry → R)
  (hκ : (parameterData F).IsSolution κ)

/-- Each refresh site checks its two diagonal ties and reads the selected
motif entry on its actual half-wire arguments. -/
noncomputable def dyadicRefreshKernelWitness :
    ∀ c v x z, MonomialWitness κ
      (((dyadicRefreshPass X P hdH hconn F hD hd κ hκ).step.term c).kernel v x z) := by
  let step := expanderRefreshStep (splitSlots X) (bitWordFinEquiv a) (splitWidths X)
    P hdH hconn F κ hκ hD hd
  exact step.reindexInputWitness (relaneIso X.slots (splitBitWord a g) X.width)
    (fun c ↦ expanderKernelWitness (splitSlots X) (bitWordFinEquiv a) (splitWidths X)
      P hdH hconn F hD hd c κ hκ)

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RefreshProcedureWitness
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Refresh witnesses in the common template alphabet

Every scheduled refresh uses the second group of parameters in the fixed
equations. Its kernel witnesses record the label multiplicities at each port
for every choice of branch and half-wire arguments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.BlockSchedule.Templates

open NetworkKernel Refresh

variable {k : Type*} [Field k] {S : BlockSchedule k}
variable (B : S.Templates) {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)

/-- Finite syntactic witnesses for each execution of the scheduled refresh,
in the same alphabet as the shrinking passes. -/
noncomputable def refreshProcedureWitnesses : (B.refreshProcedure f hf).MapWitnesses f := by
  unfold refreshProcedure
  apply Procedure.MapWitnesses.ofPass
  intro g X c v x z
  exact MonomialWitness.right f (dyadicRefreshKernelWitness X S.graph (Nat.two_pow_pos _)
    (S.port_bound.connected_and_pos S.port_order).1 B.refresh S.port_order S.degree_bounds.2
    (f ∘ Sum.inr) ((B.solution_iff f).mp hf).2 c v x z)

end Compression.BlockSchedule.Templates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkMonomialWitness
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Monomial witnesses of the shrinking kernels

For fixed old half-wires and new half-wires, a vertex first chooses each
absorbed word owned by it. It then performs the syntactic entry check of
every six-party map resident at that vertex. The successful choices retain
their parameter multiplicities in any coefficient ring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.ShrinkMotif

open NetworkKernel

variable {M V Label : Type} [Fintype M] [DecidableEq V] [Fintype Label]
variable {R : Type*} [CommRing R] {κ : Label → R}

/-- At one packed site only the resident motif-party occurrences contribute
choices or labels to the product. -/
noncomputable def partyProductWitness (site : M → Fin 6 → V) (v : V)
    {factor : ∀ m j, v = site m j → R}
    (W : ∀ m j h, MonomialWitness κ (factor m j h)) :
    MonomialWitness κ (partyProduct site v factor) :=
  (MonomialWitness.prod (fun r : {p : M × Fin 6 // site p.1 p.2 = v} ↦
    W r.1.1 r.1.2 r.2.symm)).changeValue (partyProduct_eq_resident site v factor).symm

end Compression.ShrinkMotif

namespace Compression.PackingData

open NetworkKernel WireTensor MotifGrid MotifBlocks MotifConversion MotifDemandPadding ShrinkMotif

variable {V H Tag L : Type} {d c d' pad : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c)
variable (hc : 2 ≤ c) (hd : 0 < d) (number : P.BundleNumbering) (order : P.ThickNumbering)
variable (w : Arc V H Tag L d c → ℕ) (l : Bool) (subdiv : Fin 4 → ℕ)
variable (width : P.Motif → Bool × Fin 4 → ℕ) {next : Equiv.Perm (V × Tag)}
variable {R : Type*} [CommRing R]

/-- Product of the individual map witnesses in one concrete shrinking
layout. All row and column arguments come from the site's own old fields,
absorbed words and outgoing-network half-wires. -/
noncomputable def shrinkLayoutEntryWitness
    (I : P.ShrinkIndex l subdiv next d' pad) (hpos : ∀ t, 0 < subdiv t)
    (matrix : ∀ m j, HalfBits demandSource demandTarget (P.shrinkDemandWidths number w m) j →
      HalfBits supply.src supply.dst (width m) j → R)
    {Label : Type} [Fintype Label] {κ : Label → R}
    (W : ∀ m j x y, MonomialWitness κ (matrix m j x y)) :
    let T := P.shrinkLayout hc hd number order w l subdiv width I hpos matrix
    ∀ v a h z, MonomialWitness κ (T.entry v a h z) :=
  fun v a h z ↦ partyProductWitness (P.shrinkPartySite l) v fun m j hv ↦
    W m j (P.shrinkLocalDemandArg hc hd number order w l m j (hv ▸ a))
      (P.shrinkLocalSupplyArg l subdiv width I hpos m j (hv ▸ h) (hv ▸ z))

variable {k : Type*} [Field k] {H' δ : ℝ}
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')
variable (κ : (parameterData B).Entry → R) (hκ : (parameterData B).IsSolution κ)
variable (ready : Ready d c d' δ)
variable (I : ∀ l : Bool, P.ShrinkIndex l (subdivisions d c d') next d' pad)

/-- Witness for the actual kernel selected in (7.2). The outer witness
selects the absorbed words, and the inner witnesses count one parameter
per accepted copy of each resident matrix. -/
noncomputable def shrinkKernelWitness :
    ∀ s v a z, MonomialWitness κ
      (((P.shrinkStep B κ hκ hc hd number order w ready I).term s).kernel v a z) :=
  fun s ↦
    let l := P.shrinkTermLayout B number w s
    let width := fun m ↦ P.shrinkSupplyWidths number w B m (s m)
    let matrix := fun m ↦ P.shrinkMap number w B κ m (s m)
    let T := P.shrinkLayout hc hd number order w l (subdivisions d c d')
      width (I l) ready.count_pos matrix
    T.kernelWitness (P.shrinkLayoutEntryWitness hc hd number order w l (subdivisions d c d')
      width (I l) ready.count_pos matrix fun m j x y ↦
        entryWitness κ (entry B demandMass_pos (P.shrinkDemandWidths number w m) (s m).val j x y))

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStateWitness
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter witnesses of the shrinking pass on a compressor state

The change of coordinates that packs the old site and its lane for the
shrinking step pulls the old half-wire arguments back to their packed
forms. Every surviving local witness has the same formal exponent vector.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.State

open NetworkKernel MotifBlocks MotifGrid MotifConversion PackingData ShrinkMotif

variable {a b g : ℕ} {δ factor : ℝ} (X : State a (packingLaneBits a g))
variable {k : Type*} [Field k]
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable {R : Type*} [CommRing R] (κ : (parameterData B).Entry → R)
variable (hκ : (parameterData B).IsSolution κ)
variable (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ)

/-- Classical equality test on base sites used to construct monomial witnesses for the
shrinking kernels. -/
noncomputable local instance instDecidableEqBase_1 : DecidableEq X.Base := Classical.decEq _

/-- Every entry of every selected kernel in the dyadic shrinking state
pass is a finite sum of parameter monomials. The witnesses enumerate the
absorbed words and the accepted resident matrix checks. -/
noncomputable def shrinkStateKernelWitness :
    ∀ s v x z, MonomialWitness κ (((X.shrinkStatePass B κ hκ ready).step.term s).kernel v x z) := by
  let P := X.packingData
  let hc := two_le_packingColors a
  let hd := Nat.two_pow_pos a
  let order := X.shrinkOrder
  let step := P.shrinkStep B κ hκ hc hd X.shrinkNumber order X.packingWidth ready
    (X.shrinkStateIndex ready)
  exact step.reindexInputWitness X.packingInputIso
    (P.shrinkKernelWitness hc hd X.shrinkNumber order X.packingWidth B κ hκ ready
      (X.shrinkStateIndex ready))

end Compression.State

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkProcedureWitness
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The scheduled shrinking procedure in the common parameter alphabet

Shrinking maps use the first group of labels of the two fixed templates.
The scheduled procedure retains every local hidden-field choice and every
map witness for any input network and any number of remaining lanes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.BlockSchedule.Templates

open NetworkKernel

variable {k : Type*} [Field k] {S : BlockSchedule k}
variable (B : S.Templates) {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable (i : Fin S.steps)

/-- The shrinking map at the scheduled degree contributes its parameter
multiplicities in the shrinking summand of the common alphabet. -/
noncomputable def shrinkPassWitnesses {g n : ℕ}
    (h : n = packingLaneBits (S.degreeExponent i.castSucc) g)
    (X : State (S.degreeExponent i.castSucc) n) : (B.shrinkPassAt f hf i h X).MapWitnesses f := by
  subst n
  intro sel v x z
  exact MonomialWitness.left f (X.shrinkStateKernelWitness B.shrink (f ∘ Sum.inl)
    ((B.solution_iff f).mp hf).1 (S.shrink i) sel v x z)

set_option maxHeartbeats 1200000 in
-- Elaborating the dependent input lane equality unfolds the concrete shrinking pass.
/-- All executions of a scheduled shrinking procedure have the concrete
finite parameter witnesses of their selected kernels. -/
noncomputable def shrinkProcedureWitnesses : (B.shrinkProcedure f hf i).MapWitnesses f := by
  exact Procedure.MapWitnesses.ofPass (by unfold packingFactor; positivity)
    shrink_constants.2.2.2.2.2.1.le (le_max_left 0 _)
    (fun g X ↦ B.shrinkPassAt f hf i (packingLaneBits_add _ g) X)
    (fun g X ↦ B.shrinkPassAt_positions f hf i (packingLaneBits_add _ g) X)
    (fun g X ↦ B.shrinkPassAt_energy f hf i (packingLaneBits_add _ g) X)
    (fun g X ↦ B.shrinkPassWitnesses f hf i (packingLaneBits_add _ g) X)

end Compression.BlockSchedule.Templates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressedRAMMonomials
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Monomial paths in the iterated compression of the RAM network

Equation (12.2) sums the parameter monomials of the actual compression
procedure on the padded cursor graph. The two fixed templates determine
all the local witnesses. The chosen term may change both the next state and
its kernel, at every step and in every block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.BlockSchedule.Templates

open NetworkKernel

variable {k : Type*} [Field k] {S : BlockSchedule k}
variable (B : S.Templates) {A : Type*} [CommRing A] (κ : B.Entry → A) (hκ : B.IsSolution κ)

/-- Every map entry of the scheduled block has finite monomial witnesses in
the common alphabet of the two templates. -/
noncomputable def procedureWitnesses : (B.procedure κ hκ).MapWitnesses κ :=
  S.assembleBlockWitnesses _ _ (B.shrinkProcedureWitnesses κ hκ) (B.refreshProcedureWitnesses κ hκ)

end Compression.BlockSchedule.Templates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleLists
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_coe _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.motifLaneEquiv_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.sourceLane_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_add _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_zero _root_.OAI.Computability.VPVNP.Compression.sourcePosition_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.Compression.translateArc_add _root_.OAI.Computability.VPVNP.Compression.translateArc_zero _root_.OAI.Computability.VPVNP.Compression.translateSite_add _root_.OAI.Computability.VPVNP.Compression.translateSite_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

/-- A packed site and one of its outgoing slots, identifying the bundle at that port. -/
abbrev Port (V Tag L : Type*) (d : ℕ) := Site V Tag L × Fin d
/-- The choice of a thick-wire payload row or a CD motif row at a packed port. -/
abbrev Bucket (V Tag L : Type*) (d : ℕ) := Port V Tag L d ⊕ Port V Tag L d

/-- The left summand receives thick wires, the right summand receives motifs. -/
def bucketOf (a : Arc V H Tag L d c) : Bucket V Tag L d :=
  if h : P.thick (sourcePosition a) ∧ P.thick (sourcePosition (P.actual a))
  then .inl a.1 else .inr (P.bundle ⟨a,h⟩)

@[simp] theorem bucketOf_thick (a : P.ThickWire) : bucketOf P a.val = .inl a.val.1 := by
  simp [bucketOf, a.prop]

@[simp] theorem bucketOf_motif (m : P.Motif) : bucketOf P m.val = .inr (P.bundle m) := by
  simp [bucketOf, m.prop]

/-- Contiguous bundle indices, with slot number varying fastest. -/
def portIndex (site : Site V Tag L ≃ Fin n) : Port V Tag L d ≃ Fin (n*d) :=
  (site.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv

end CompressorRecords.BundleLists

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkMotifOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The physical order of shrinking terms

A CD occurrence is stored in the row of its assigned port, at the
lane-relative rank used to split the AB bundle. The product of the two
ordinals indexes the dense demand, term and score arrays.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkMotifOrder

open Compression Compression.PackingData

variable {V H Tag L : Type} {n d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (site : Site V Tag L ≃ Fin n)

/-- Bundle ordinal followed by the CD rank inside that bundle. -/
def number : P.Motif ≃ Fin ((n*d)*pieceCount d c) :=
  (((Equiv.sigmaFiberEquiv P.bundle).symm.trans (Equiv.sigmaEquivProdOfEquiv cd)).trans
    ((BundleLists.portIndex site).prodCongr (Equiv.refl _))).trans finProdFinEquiv

/-- The dense order uses the same base, tag and lane numerals as the
shrinking graph scans. -/
noncomputable abbrev stateNumber {a g : ℕ} (X : State a (packingLaneBits a g)) :=
  number X.packingData X.shrinkNumber (Shrink.packedIndex X.baseIndex)

/-- The cardinal-length form can be used directly by history readers. -/
noncomputable def entries {a g : ℕ} (X : State a (packingLaneBits a g)) :
    Fin (Fintype.card X.packingData.Motif) ≃ X.packingData.Motif :=
  let e := stateNumber X
  (finCongr ((Fintype.card_congr e).trans (Fintype.card_fin _))).trans e.symm

end CompressorRecords.ShrinkMotifOrder

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterBits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-width binary choices for a primed node

The root degree on the stack determines how many words to read. Each location,
split or child state has one little-endian encoding. A choice word outside its
required range, or a call with excess or missing bits, is rejected.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open BurstRAM

variable {n m s w : ℕ}

/-- Canonical little-endian representation of an in-range natural. -/
def digits (w k : ℕ) : List Bool := wordBits (Fin.ofNat (2^w) k)

/-- Consume a word and check the upper bound on its value. -/
def takeBounded (w bound : ℕ) (bits : List Bool) : Option (Fin bound × List Bool) := do
  let (v, tail) ← takeWord w bits
  if hv : v.val < bound then return (⟨v.val, hv⟩, tail) else none

theorem takeBounded_eq (bound : ℕ) (hfit : bound ≤ 2^w) (bits : List Bool)
    (i : Fin bound) (tail : List Bool) :
    takeBounded w bound bits = some (i, tail) ↔ bits = digits w i.val ++ tail := by
  constructor
  · intro h
    cases hr : takeWord w bits with
    | none => simp [takeBounded, hr] at h
    | some v =>
      obtain ⟨v, rest⟩ := v
      by_cases hv : v.val < bound
      · simp [takeBounded, hr, hv] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa [digits] using (takeWord_eq_some_iff ..).1 hr
      · simp [takeBounded, hr, hv] at h
  · rintro rfl
    let a : Word w := ⟨i.val, i.isLt.trans_le hfit⟩
    have ha : Fin.ofNat (2^w) i.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have hr : takeWord w (digits w i.val ++ tail) = some (a,tail) :=
      (takeWord_eq_some_iff ..).2 (by rw [digits, ha])
    simp [takeBounded, hr, a, i.isLt]

end PrimedCounter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordChoices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the outer compressor term choices

In the second shrinking scan of Appendix E, and in the corresponding port-block
scan, the term index consists of one integer per supply edge. The reader checks
each binary word against the payload cap and tests the quadratic energy of the
result. Its successful streams are in bijection with the outer indices of
Theorem 6.1. The readers compose in motif order and along branch-dependent
compression passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

namespace ChoiceReader

universe u
variable {α : Type u} {β : Type*}

/-- One checked machine-word candidate. -/
def bounded (w bound : ℕ) (h : bound ≤ 2 ^ w) : ChoiceReader (Fin bound) where
  encode a := PrimedCounter.digits w a.val
  read := PrimedCounter.takeBounded w bound
  read_iff := PrimedCounter.takeBounded_eq bound h

end ChoiceReader

open MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

/-- The bound on each coordinate checked before the quadratic admission test. -/
abbrev outerCap (demand : D → ℕ) :=
  MotifAdmission.payloadCap q (repetitions B demand) B.scale B.radius

/-- With zero repetitions every payload is forced to zero and no choice bit is used. -/
def coordinateBits (demand : D → ℕ) (w : ℕ) :=
  if repetitions B demand = 0 then 0 else w

theorem coordinate_fit (demand : D → ℕ) (w : ℕ) (hw : outerCap B demand < 2 ^ w) :
    outerCap B demand + 1 ≤ 2 ^ coordinateBits B demand w := by
  by_cases h : repetitions B demand = 0
  · simp [coordinateBits, outerCap, MotifAdmission.payloadCap, h]
  · simpa [coordinateBits, h] using hw

def admittedBoxEquiv (demand : D → ℕ) (hq : ∀ e, 0 < q e) :
    {v : S → Fin (outerCap B demand + 1) //
      MotifAdmission.admit q (fun e => (v e).val) (repetitions B demand) B.scale B.radius = true}
      ≃ ↥(outerIndices B demand) where
  toFun v := ⟨fun e => (v.val e).val, (mem_outerIndices_iff B hq _ _).mpr v.property⟩
  invFun v :=
    let h := (mem_outerIndices_iff B hq _ _).mp v.property
    ⟨fun e => ⟨v.val e, Nat.lt_succ_of_le (MotifAdmission.payload_le_cap q hq _ _ _ _ h e)⟩, h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The concrete binary reader for exactly the terms of the fixed conversion.
The numbering of the supply edges is chosen once for the motif. -/
def outerReader {n : ℕ} (order : Fin n ≃ S) (hq : ∀ e, 0 < q e) (demand : D → ℕ)
    (w : ℕ) (hw : outerCap B demand < 2 ^ w) : ChoiceReader ↥(outerIndices B demand) :=
  let cap := outerCap B demand + 1
  let one := ChoiceReader.bounded (coordinateBits B demand w) cap (coordinate_fit B demand w hw)
  let box := (ChoiceReader.vector n (fun _ => Fin cap) (fun _ => one)).reindex
    (Equiv.arrowCongr order (Equiv.refl (Fin cap)))
  (box.restrict (fun v => MotifAdmission.admit q (fun e => (v e).val)
    (repetitions B demand) B.scale B.radius)).reindex (admittedBoxEquiv B demand hq)

/-- One complete ordered pass over the motifs, as in the shrinking and
degree-refresh scans. Demand widths may vary independently from motif to motif. -/
def motifPassReader {I : Type} {n t : ℕ} (motifs : Fin t ≃ I) (edges : Fin n ≃ S)
    (hq : ∀ e, 0 < q e) (demand : I → D → ℕ) (w : ℕ) (hw : ∀ i, outerCap B (demand i) < 2 ^ w) :
    ChoiceReader ((i : I) → ↥(outerIndices B (demand i))) :=
  (ChoiceReader.vector t _ (fun j => outerReader B edges hq (demand (motifs j)) w (hw (motifs j)))).reindex
    (Equiv.piCongrLeft (fun i => ↥(outerIndices B (demand i))) motifs)

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

/-- The arguments of a placement kernel only mention fields owned here. -/
def fiberEquiv {I V : Type} (p : I → V) (B : I → Type) (v : V) :
    ((i : {i // v = p i}) → B i.val) ≃ Placed p B v where
  toFun f i hi := f ⟨i,hi⟩
  invFun f i := f i.val i.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- Only fields in the stored preimage list are consumed. -/
def fiber {I V : Type} (p : I → V) {B : I → Type} (v : V)
    (order : Order {i // v = p i}) (c : ∀ i, ChoiceReader (B i)) : ChoiceReader (Placed p B v) :=
  (order.reader fun i => c i.val).reindex (fiberEquiv p B v)

/-- An actual arc carries its declared number of bits, including the empty word. -/
def bitField (w : ℕ) : ChoiceReader (Fin w → Bool) :=
  (ChoiceReader.bounded w (2 ^ w) le_rfl).reindex (RAMSerialization.wordBits w)

@[simp] theorem bitField_length (w : ℕ) (z : Fin w → Bool) : ((bitField w).encode z).length = w := by
  simp [bitField, ChoiceReader.reindex, ChoiceReader.bounded, PrimedCounter.digits]

/-- The old and final payloads in a lifted compressor state have explicit bit readers. -/
def statePayload {a g : ℕ} (X : Compression.State a g) (e : X.network.Edge) :
    ChoiceReader (X.network.Payload e) := bitField (X.width ((e.1.1,e.2),e.1.2))

/-- Reader for an impossible local choice. Every input stream fails to decode. -/
def reject : ChoiceReader Empty where
  encode x := nomatch x
  read _ := none
  read_iff _ x := nomatch x

/-- Reader for a successful deterministic local check. It returns the unique choice and
consumes zero bits. -/
def accept : ChoiceReader Unit := ChoiceReader.single () (fun _ => rfl)

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}

/-- A layout sums over one word per absorbed wire. Each map entry sees the
entire resulting local assignment, including a shared field at both ends. -/
def layoutReader {N : Network} (L : Layout A N) (W : ∀ v a h z, MonomialWitness κ (L.entry v a h z))
    (hidden : ∀ e, ChoiceReader (L.Label e)) (owners : ∀ v, Order {e // v = L.owner e})
    (entry : ∀ v a h z, ChoiceReader (W v a h z).Choice)
    (v : L.output.Site) (a : Placed L.place N.Half v) (z : L.output.Half v) :
    ChoiceReader (L.kernelWitness W v a z).Choice :=
  (fiber L.owner v (owners v) hidden).sigma (fun h => entry v a h z)

/-- Per-site field and child orders from the descriptor of a selected term. -/
structure LocalOrder {N : Network} (t : Term A N) where
  /-- Traversal order of the input sites placed at each output site of the term. -/
  children : ∀ v, Order (t.Preimage v)
  /-- Order in which to read the outgoing half-wire payloads at each input site. -/
  outgoing : ∀ u, Order {e // u = N.src e}
  /-- Order in which to read the incoming half-wire payloads at each input site, after its
  outgoing payloads. -/
  incoming : ∀ u, Order {e // u = N.dst e}

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationKernels
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary readers at the two compression kernels

The shrinking kernel reads a separate word for each locally absorbed edge
and traverses all six-party entries resident at the site. The degree refresh
tests its diagonal segments and evaluates a single entry. The fixed motif
evaluator produces the ordered list of parameter names even before scalar
specialization.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel CompressorRecords MotifGrid MotifBlocks MotifConversion MotifDemandPadding MotifSelector

section Motif

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
  {a b : D → J}
  {P : Supply J S}
  {p : D → ℚ}
  {q : S → ℚ}
  {H H' : ℝ}
  (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

/-- The metered entry interpreter returns the exact parameter list, including
repeated labels and the empty success at zero repetitions. -/
theorem runEntry_list [DecidableEq J] (hp : ∀ i, 0 < p i) (w : D → ℕ) (v : S → ℕ)
    (j : J) (x : HalfBits a b w j) (y : Half P (fun e => Word (supplyWidths B w v e)) j) :
    (runEntry B hp w v j (MotifEntry.demandBits a b j x)
      (mapHalf P (fun _ => MotifEntry.inputBits) y)).1 = (entry B hp w v j x y).map List.ofFn := by
  unfold runEntry entry
  erw [MotifEntry.run_value]
  unfold MotifEntry.describe MotifEntry.labels
  erw [MotifEntry.indices_eq_groupedIndices (u := repetitions B w) P (basePayload B) (selectorTable B) (fun s => by simp [selectorTable])]
  simp_rw [MotifEntry.demandFields_eq a b (demand_le B hp w)]
  rw [Option.map_map]
  rfl

variable {R : Type*} [CommRing R] {Label : Type} [Fintype Label] (κ : Label → R)

/-- The executable check branches only on the output of the interpreter. -/
def listedEntryReader {u : ℕ} (idx : Option (Fin u → Label)) (names : Option (List Label))
    (hn : names = idx.map List.ofFn) : ChoiceReader (entryWitness κ idx).Choice :=
  let raw : ChoiceReader (if names.isSome then Unit else Empty) := by
    split <;> first | exact accept | exact reject
  have h : (if names.isSome then Unit else Empty) = (entryWitness κ idx).Choice := by
    cases idx <;> subst names <;> rfl
  raw.reindex (Equiv.cast h)

/-- Check a party's motif entry on the supplied demand and supply halves. The interpreter's
optional parameter list determines rejection or a unique zero-bit choice. -/
noncomputable def motifEntryReader [DecidableEq J] (κ : (parameterData B).Entry → R) (hp : ∀ i, 0 < p i)
    (w : D → ℕ) (v : S → ℕ) (j : J) (x : HalfBits a b w j) (y : Half P (fun e => Word (supplyWidths B w v e)) j) :
    ChoiceReader (entryWitness κ (entry B hp w v j x y)).Choice :=
  listedEntryReader κ _ _ (runEntry_list B hp w v j x y)

end Motif

section Shrink

open Compression Compression.PackingData Compression.ShrinkMotif WireTensor
open scoped Classical

variable {V H Tag L : Type}
  {d c d' pad : ℕ}
  [AddCommGroup H]
  [AddCommGroup Tag]
  [AddCommGroup L]
  [Fintype V]
  [Fintype H]
  [Fintype Tag]
  [Fintype L]
  [DecidableEq V]
  [DecidableEq Tag]
  [DecidableEq L]
  (P : PackingData V H Tag L d c)
  (hc : 2 ≤ c)
  (hd : 0 < d)
  (number : P.BundleNumbering)
  (order : P.ThickNumbering)
  (w : Arc V H Tag L d c → ℕ)
  {next : Equiv.Perm (V × Tag)}
  {k R : Type*}
  [_root_.Field k]
  [CommRing R]
  {H' δ : ℝ}
  (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')
  (κ : (parameterData B).Entry → R)
  (hκ : (parameterData B).IsSolution κ)
  (ready : Ready d c d' δ)
  (I : ∀ l : Bool, P.ShrinkIndex l (subdivisions d c d') next d' pad)
  (s : ∀ m, P.ShrinkChoice number w B m)

/-- The shrinking choice is parsed from absorbed words followed by resident
map checks on the selected layout's sliced old and new indices. -/
noncomputable def shrinkReader
    (owners : ∀ v, Order {e // v = P.shrinkInternalOwner (P.shrinkTermLayout B number w s) e})
    (maps : ∀ v, Order {p : P.Motif × Fin 6 // P.shrinkPartySite (P.shrinkTermLayout B number w s) p.1 p.2 = v})
    (v a z) :
    ChoiceReader (P.shrinkKernelWitness hc hd number order w B κ hκ ready I s v a z).Choice :=
  let l := P.shrinkTermLayout B number w s
  let widths := fun m => P.shrinkSupplyWidths number w B m (s m)
  let sd := subdivisions d c d'
  let T := P.shrinkLayout hc hd number order w l sd widths (I l) ready.count_pos
    (fun m => P.shrinkMap number w B κ m (s m))
  let W := P.shrinkLayoutEntryWitness hc hd number order w l sd widths (I l) ready.count_pos
    (fun m => P.shrinkMap number w B κ m (s m)) (fun m j x y =>
      entryWitness κ (entry B demandMass_pos (P.shrinkDemandWidths number w m) (s m).val j x y))
  layoutReader T W (fun e => ChoiceReader.bounded (widths e.1 (!l,e.2)) _ le_rfl) owners
    (fun v a h z => (maps v).reader fun r =>
      motifEntryReader B κ demandMass_pos (P.shrinkDemandWidths number w r.1.1) (s r.1.1).val r.1.2
        (P.shrinkLocalDemandArg hc hd number order w l r.1.1 r.1.2 (r.2.symm ▸ a))
        (P.shrinkLocalSupplyArg l sd widths (I l) ready.count_pos r.1.1 r.1.2 (r.2.symm ▸ h) (r.2.symm ▸ z)))
    v a z

end Shrink

section Refresh

open Compression Compression.Refresh SpectralGeometry Compression.DegreeRefresh
open scoped Classical

variable {k : Type*}
  [_root_.Field k]
  {D dH d₀ : ℕ}
  {K K' : ℝ}
  {V E L : Type}
  [Fintype V]
  [Fintype E]
  [Fintype L]
  [AddCommGroup E]
  [AddCommGroup L]
  (G : Compression.LiftedSlots V D (E × L))
  (port : E ≃ Fin D)
  (w : (V × Fin D) × (E × L) → ℕ)
  (P : RegularArcGraph (Fin D) dH)
  (hdH : 0 < dH)
  (hconn : (arcSupportGraph P.multiplicity).Connected)
  (F : FixedBlock k tieSource tieTarget (expanderSupply P hdH hconn)
    (realWidths tieMass) (realWidths (expanderMass d₀)) K K')
  (hD : 1 < D)
  (hd : dH + 1 ≤ d₀)
  (c : BlockChoices G port w P hdH hconn F)
  {R : Type*}
  [CommRing R]
  [Fintype (parameterData F).Entry]
  (κ : (parameterData F).Entry → R)
  (hκ : (parameterData F).IsSolution κ)

/-- Run the same two external-segment tests as the refresh map, then
interpret the selected motif on its actual demand and supply arguments. -/
noncomputable def refreshNames (v : (V × Fin D) × L)
    (a : Placed (refreshPositions port) (actualWireGraph G w).Half v)
    (z : (expanderBranchGraph G port w P hdH hconn F hD hd c).Half v) : Option (List (parameterData F).Entry) :=
  let p := promotedSites.symm v
  let t := oldPortMatching G port
  let widths := groupedWidths port w
  let dst := bundleTarget G
  let n := blockSupplyWidths G port w P hdH hconn F c
  let C := fun s e ↦ Fin (2 ^ n s e)
  let old := originalIso G port w
  let new := promotedIso G port w P.toSlotGraph hD hd C n (fun s e ↦ (wordIndex (n s e)).symm)
  let x := old.pullHalf p (a (originalSites port p) (by simp [p, originalSites, promotedSites, refreshPositions]))
  let u := new.pullHalf p z
  let seg := incidentPortSegments t dst (oldPortMatching_bundle G port) widths p
    (u.1 (.inl p) rfl) (u.2 (.inl (dst.symm p)) (dst.apply_symm_apply p).symm)
  let y := supplyHalf (R := ℤ) dst widths Prod.fst (fun e ↦ (P.reverse e).1) C (d₀ - (dH + 1)) p u
  if x.1 ((p.1,p.2),p.2) rfl = seg.1 p.2 ∧
      seg.2 p.2 = incomingHalf (R := ℤ) t widths p.1 p.2 p.2 x then
    (runEntry F (fun _ ↦ zero_lt_one) (blockDemandWidths G port w p.1) (c p.1).val p.2
      (MotifEntry.demandBits _ _ p.2 (portInput (R := ℤ) t widths p.1 p.2 x seg))
      (mapHalf _ (fun _ => MotifEntry.inputBits) y)).1
  else none

omit [Fintype (parameterData F).Entry] in
theorem refreshNames_spec (v a z) :
    refreshNames G port w P hdH hconn F hD hd c v a z =
      (refreshEntryIndices G port w P hdH hconn F hD hd c (promotedSites.symm v) a z).map List.ofFn := by
  unfold refreshNames refreshEntryIndices
  dsimp only
  split_ifs
  · exact runEntry_list ..
  · rfl

/-- At a refreshed port the two ties and the entry checks determine its
choice entirely from the arguments already supplied by the descriptor. -/
noncomputable def refreshReader (v a z) :
    ChoiceReader (expanderKernelWitness G port w P hdH hconn F hD hd c κ hκ v a z).Choice :=
  listedEntryReader κ _ _ (refreshNames_spec G port w P hdH hconn F hD hd c v a z)

end Refresh
end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationHistoryBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

/-- Data for reading one compression term's contribution at an output site, including the child
order, input payload readers, and local kernel witnesses. -/
structure TermParsers (κ : Label → A) (t : Term A N) where
  /-- Orders of the children at each output site and of the two families of incident arcs at
  each child. -/
  order : LocalOrder t
  /-- Binary reader for the payload type of each input arc, used to encode the children's
  half-wire assignments. -/
  payload : ∀ e, ChoiceReader (N.Payload e)
  /-- Monomial expansion of the local kernel for each output site, placed input assignment, and
  output half-wire assignment. -/
  witness : ∀ v a z, MonomialWitness κ (t.kernel v a z)
  /-- Binary reader for a choice in the local kernel's monomial expansion at the supplied
  arguments. -/
  read : ∀ v a z, ChoiceReader (witness v a z).Choice

section Slots

variable {a b g n : ℕ} (X : State a g)

/-- The outgoing descriptor list has the native outgoing-slot order. -/
def outgoingOrder (u : X.network.Site) : Order {e // u = X.network.src e} :=
  ⟨2^a, ⟨fun j => ⟨(u,j),rfl⟩, fun e => e.1.2, fun _ => rfl,
    fun e => Subtype.ext (Prod.ext e.2 rfl)⟩⟩

/-- The incoming descriptor list follows the inverse slot permutation.
Thus parallel arcs appear at their own incoming and outgoing positions. -/
def incomingOrder (u : X.network.Site) : Order {e // u = X.network.dst e} :=
  let t := X.slots.actualGraph.target
  ⟨2^a, ((outgoingOrder X u).entries).trans (t.symm.subtypeEquiv
    (p := fun e : (X.Base × BitWord g) × Fin (2^a) => u = X.network.src e)
    (q := fun e => u = X.network.dst e) fun e => by change (u = e.1) ↔ u = (t (t.symm e)).1; simp)⟩

end Slots

/-- Supply the fixed native slot numbering and use only the recorded list
of old child positions at each output site. -/
def stateOrder {a g : ℕ} (X : State a g) (t : Term A X.network)
    (children : ∀ v, Order (t.Preimage v)) : LocalOrder t :=
  ⟨children, outgoingOrder X, incomingOrder X⟩

section ShrinkState

open State MotifBlocks MotifGrid MotifConversion PackingData ShrinkMotif

variable {a b g : ℕ}
  {δ factor : ℝ}
  (X : State a (packingLaneBits a g))
  {k : Type*}
  [_root_.Field k]
  (B : FixedBlock k demandSource demandTarget supply
    (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
  {R : Type*}
  [CommRing R]
  (κ : (parameterData B).Entry → R)
  (hκ : (parameterData B).IsSolution κ)
  (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ)
  (s : X.ShrinkSelection B)

variable (owners : ∀ v, Order {e // v = X.packingData.shrinkInternalOwner
    (X.packingData.shrinkTermLayout B X.shrinkNumber X.packingWidth s) e})
  (maps : ∀ v, Order {p : X.packingData.Motif × Fin 6 // X.packingData.shrinkPartySite
    (X.packingData.shrinkTermLayout B X.shrinkNumber X.packingWidth s) p.1 p.2 = v})
  (children : ∀ v, Order (((X.shrinkStatePass B κ hκ ready).step.term s).Preimage v))

set_option maxHeartbeats 1200000 in
/-- Parse the shrinking pass in the dyadic state coordinates actually used
by the scheduled procedure. -/
noncomputable def shrinkStateParsers : TermParsers (N := X.network) κ ((X.shrinkStatePass B κ hκ ready).step.term s) where
  order := stateOrder X _ children
  payload := statePayload X
  witness := X.shrinkStateKernelWitness B κ hκ ready s
  read := fun v _ _ => shrinkReader X.packingData (two_le_packingColors _) (Nat.two_pow_pos _)
    X.shrinkNumber X.shrinkOrder X.packingWidth B κ hκ ready (X.shrinkStateIndex ready)
    s owners maps v _ _

end ShrinkState

section RefreshState

open Refresh DegreeRefresh MotifConversion SpectralGeometry

variable {a g a₀ dH : ℕ}
  {k : Type*}
  [_root_.Field k]
  {K K' : ℝ}
  (X : State a (a + g))
  (P : RegularArcGraph (Fin (2 ^ a)) dH)
  (hdH : 0 < dH)
  (hconn : (arcSupportGraph P.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply P hdH hconn) (2 ^ a₀) K K')
  (hD : 1 < 2 ^ a)
  (hd : dH + 1 ≤ 2 ^ a₀)
  {R : Type*}
  [CommRing R]
  (κ : (parameterData F).Entry → R)
  (hκ : (parameterData F).IsSolution κ)
  (c : DyadicRefreshChoice X P hdH hconn F)

variable (children : ∀ v, Order (((dyadicRefreshPass X P hdH hconn F hD hd κ hκ).step.term c).Preimage v))

set_option maxHeartbeats 1200000 in
/-- The degree-refresh map in the same coordinates as the actual block execution. -/
noncomputable def refreshStateParsers : TermParsers (N := X.network) κ ((dyadicRefreshPass X P hdH hconn F hD hd κ hκ).step.term c) where
  order := stateOrder X _ children
  payload := statePayload X
  witness := dyadicRefreshKernelWitness X P hdH hconn F hD hd κ hκ c
  read := fun v _ _ => refreshReader (splitSlots X) (bitWordFinEquiv a) (splitWidths X)
    P hdH hconn F hD hd c κ hκ v _ _

end RefreshState
end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationAssembly
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary readers for the repeated RAM compressor

The branch selectors read the admitted payload coordinates of each motif.
At the selected term, the layout reader consumes the absorbed fields and
checks the local map entries. These choices compose along the same
branch-dependent executions as the monomial witnesses of equation (12.2).
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open CompressorRecords Compression NetworkKernel
open scoped Classical

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

/-- Site order follows the stored base numbering and the binary lane
coordinate. Each site's outgoing slots then occur in slot-number order. -/
def siteOrder {a g : ℕ} (X : State a g) : Order X.network.Site :=
  Order.prod ⟨_, X.baseIndex.symm⟩ ⟨_, (bitWordFinEquiv g).symm⟩

/-- A descriptor supplies the selection parser and the ordered data for
each of the resulting local kernel checks. The old arc payloads are the
bit words in the current lifted state. -/
structure PassReaders {a g b n : ℕ} {X : State a g} (p : StatePass R X b n)
    (W : p.MapWitnesses κ) where
  /-- Binary reader for the choice of term at this pass. The selected index determines which
  local ordering, kernel readers and successor state apply. -/
  select : ChoiceReader p.step.Choice
  /-- For each selected term, specify the order of each site's children and the outgoing and
  incoming incidences read at those children. -/
  order : ∀ i, LocalOrder (p.step.term i)
  /-- Reader for the local monomial witness at output site `v` of term `i`, given the old
  half-edge assignments `x` of its children and the new half-edge assignment `z`. -/
  kernel : ∀ i v x z, ChoiceReader (W i v x z).Choice

/-- All the local parsers, indexed by the original execution and its
monomial witnesses. -/
def ExecutionReaders {a g b n : ℕ} {X : State a g} :
    (E : StateExecution R b n X) → E.MapWitnesses κ → Type
  | .done _, _ => Unit
  | .more p tail, W => PassReaders p W.1 × ((i : p.step.Choice) → ExecutionReaders (tail i) (W.2 i))

/-- When two executions are joined, read the continuation selected by the
full choice of the first execution, preserving the same selector stream. -/
noncomputable def bindReaders {b' n' a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (f : (z : E.Choices) → StateExecution R b' n' (E.finalState z))
    (W : E.MapWitnesses κ) (V : ∀ z, (f z).MapWitnesses κ)
    (r : ExecutionReaders E W) (s : ∀ z, ExecutionReaders (f z) (V z)) :
    ExecutionReaders (E.bind f) (E.bindWitnesses f W V) := by
  induction E with
  | done X => exact s ()
  | more p tail ih => exact ⟨r.1, fun i => ih i _ (W.2 i) (fun z => V ⟨i,z⟩) (r.2 i) (fun z => s ⟨i,z⟩)⟩

variable {a b l d : ℕ} {μ : ℝ}

/-- Readers on every input with the correct number of lanes. -/
abbrev ProcedureReaders (P : Procedure R a b l d μ) (W : P.MapWitnesses κ) :=
  ∀ g n h X, ExecutionReaders (P.run g n h X) (W g n h X)

namespace ProcedureReaders

/-- Supply the empty execution reader for the identity procedure. Its input is already the
final state, so there is no pass choice or kernel to parse. -/
def id (a : ℕ) (κ : L → R) : ProcedureReaders (Procedure.id R a) (Procedure.MapWitnesses.id a κ) := by
  intro g n h X
  have hn := h.trans (Nat.zero_add g)
  subst g
  exact ()

/-- Lift readers for each admissible input of a single pass to readers for its one-step
procedure. Each term uses the supplied pass reader and leads directly to the terminal
execution. -/
def ofPass {C : ℝ} (hd : 0 < d) (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (f : ∀ g (X : State a (l + g)), StatePass R X b g)
    (hc : ∀ g X (i : (f g X).step.Choice), X.positions = d * ((f g X).next i).positions)
    (he : ∀ g X (i : (f g X).step.Choice),
      ((f g X).next i).energy ≤ μ * X.energy + C * (X.positions : ℝ) ^ 2)
    (W : ∀ g X, (f g X).MapWitnesses κ) (r : ∀ g X, PassReaders (f g X) (W g X)) :
    ProcedureReaders (Procedure.ofPass hd hμ hC f hc he) (Procedure.MapWitnesses.ofPass hd hμ hC f hc he W) := by
  intro g n h X
  subst n
  exact ⟨r g X, fun _ => ()⟩

/-- Compose two procedure readers along their executions. Each full choice of the first
procedure supplies the final state on which the second procedure's reader starts. -/
noncomputable def seq {c l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ} {Q : Procedure R b c l' d' ν}
    {W : P.MapWitnesses κ} {V : Q.MapWitnesses κ} (r : ProcedureReaders P W) (s : ProcedureReaders Q V) :
    ProcedureReaders (P.seq Q) (W.seq V) :=
  fun g n h X =>
    let E := P.run (l'+g) n (h.trans (Nat.add_assoc l l' g)) X
    bindReaders E _ (W _ _ _ X) _ (r _ _ _ X) (fun z => s _ _ _ (E.finalState z))

/-- Transport readers and their map witnesses across equalities of the procedure's input and
output exponents, consumed lanes, position factor and energy coefficient. -/
def reindex {a' b' l' d' : ℕ} {μ' : ℝ} {P : Procedure R a b l d μ} {W : P.MapWitnesses κ}
    (r : ProcedureReaders P W) {ha : a = a'} {hb : b = b'} {hl : l = l'} {hd : d = d'} {hμ : μ = μ'} :
    ProcedureReaders (P.reindex ha hb hl hd hμ) W.reindex := by
  subst a' b' l' d' μ'
  exact r

end ProcedureReaders

/-- Build readers for `T` iterations of a procedure that consumes `l` lane bits each time and
leaves `g` at the end. The continuation uses the state selected by the preceding iteration. -/
noncomputable def repeatReaders {P : Procedure R a a l d μ} {W : P.MapWitnesses κ} (r : ProcedureReaders P W) (g : ℕ) :
    (T n : ℕ) → (h : n = T*l + g) → (X : State a n) →
      ExecutionReaders (P.repeatExecution g T n h X) (Procedure.repeatWitnesses W g T n h X)
  | 0, n, h, X => ProcedureReaders.id a κ g n (by simpa using h) X
  | t+1, n, h, X =>
    let E := P.run (t*l+g) n (by rw [h, Nat.succ_mul]; omega) X
    bindReaders E _ _ _ (r _ _ _ X) (fun z => repeatReaders r g t _ rfl (E.finalState z))


open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

variable {k : Type*} [Field k] (S : BlockSchedule k)

noncomputable def prefixReaders (shrink : S.ShrinkProcedures R)
    (W : ∀ i : Fin S.steps, (shrink i).MapWitnesses κ)
    (r : ∀ i, ProcedureReaders (shrink i) (W i)) (j : ℕ) (hj : j ≤ S.steps) :
    ProcedureReaders (S.shrinkPrefix shrink j hj) (prefixWitnesses S shrink W j hj) :=
  match j with
  | 0 => by
    simp only [prefixWitnesses, BlockSchedule.shrinkPrefix]
    exact (ProcedureReaders.id _ κ).reindex
  | j + 1 => by
    simp only [prefixWitnesses, BlockSchedule.shrinkPrefix]
    exact ((prefixReaders shrink W r j (by omega)).seq (r ⟨j,hj⟩).reindex).reindex

/-- Assemble readers for one scheduled block. Compose the readers of all shrink levels in
schedule order, then attach the refresh reader at the state reached by that sequence. -/
noncomputable def assembleReaders (shrink : S.ShrinkProcedures R) (refresh : S.RefreshProcedure R)
    (W : ∀ i : Fin S.steps, (shrink i).MapWitnesses κ) (V : refresh.MapWitnesses κ)
    (r : ∀ i, ProcedureReaders (shrink i) (W i)) (s : ProcedureReaders refresh V) :
    ProcedureReaders (S.assembleBlock shrink refresh) (S.assembleBlockWitnesses shrink refresh W V) := by
  unfold BlockSchedule.assembleBlock BlockSchedule.assembleBlockWitnesses
  exact ((prefixReaders S shrink W r S.steps le_rfl).reindex.seq s).reindex


section Selectors

open MotifGrid MotifBlocks MotifConversion MotifSelector

variable {J D E I : Type} [Fintype J] [Fintype D] [Fintype E] [Fintype I]
  {src dst : D → J} {P : Supply J E} {p : D → ℚ} {q : E → ℚ} {H H' : ℝ}
  (B : FixedBlock k src dst P (realWidths p) (realWidths q) H H')
  (motifs : Order I) (edges : Order E) (hq : ∀ e, 0 < q e) (demand : I → D → ℕ)

/-- One common word width for all nonzero-demand motifs of the pass. -/
noncomputable def selectorWidth : ℕ := (Finset.univ.sup (fun i => outerCap B (demand i))).size

theorem selector_fits (i : I) : outerCap B (demand i) < 2 ^ selectorWidth B demand :=
  (Finset.le_sup (f := fun j => outerCap B (demand j)) (Finset.mem_univ i)).trans_lt (Nat.lt_size_self _)

/-- Read the admitted coordinates in the fixed motif and supply-edge orders. -/
noncomputable def selectPass : ChoiceReader ((i : I) → ↥(outerIndices B (demand i))) :=
  motifPassReader B motifs.entries edges.entries hq demand (selectorWidth B demand) (selector_fits B demand)

end Selectors

section Concrete

variable {S} (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)

open MotifGrid MotifConversion ShrinkMotif Refresh

/-- The dense term row is the packed bundle ordinal followed by its CD
rank. This is the same row the native demand and term scans visit. -/
noncomputable def shrinkMotifOrder {a g : ℕ} (X : State a (packingLaneBits a g)) :
    Order X.packingData.Motif :=
  ⟨Fintype.card X.packingData.Motif, CompressorRecords.ShrinkMotifOrder.entries X⟩

set_option maxHeartbeats 2000000 in
/-- Construct the selector and kernel readers of shrink level `i`. They enumerate packed motifs
and the eight supply edges, then read each chosen term's absorbed fields and local map
choices in the restricted site orders. -/
noncomputable def shrinkPassReaders (i : Fin S.steps) {g n : ℕ}
    (h : n = packingLaneBits (S.degreeExponent i.castSucc) g)
    (X : State (S.degreeExponent i.castSucc) n) :
    PassReaders (B.shrinkPassAt f hf i h X) (B.shrinkPassWitnesses f hf i h X) := by
  subst n
  let motifs := shrinkMotifOrder X
  let edges := Order.prod ⟨2, finTwoEquiv⟩ (Order.fin 4)
  let parsers := fun s => shrinkStateParsers X B.shrink (f ∘ Sum.inl) ((B.solution_iff f).mp hf).1
    (S.shrink i) s (fun _ => (motifs.prod (Order.fin 4)).restrict _)
    (fun _ => (motifs.prod (Order.fin 6)).restrict _) (fun _ => (siteOrder X).restrict _)
  exact ⟨selectPass B.shrink motifs edges supplyMass_pos
    (X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth),
    fun s => (parsers s).order, fun s => (parsers s).read⟩

set_option maxHeartbeats 2000000 in
/-- Equip the one-pass shrink procedure at level `i` with its concrete binary readers for every
input state satisfying the packing lane count. -/
noncomputable def shrinkProcedureReaders (i : Fin S.steps) :
    ProcedureReaders (B.shrinkProcedure f hf i) (B.shrinkProcedureWitnesses f hf i) :=
  ProcedureReaders.ofPass _ _ _ _ _ _ _
    (fun g X => shrinkPassReaders B f hf i (packingLaneBits_add _ g) X)

/-- Construct the refresh procedure's readers by enumerating base–lane motifs and port–expander
supply edges. After the admitted payload choice, the local parsers use the restricted site
order to read the selected term. -/
noncomputable def refreshProcedureReaders :
    ProcedureReaders (B.refreshProcedure f hf) (B.refreshProcedureWitnesses f hf) := by
  apply ProcedureReaders.ofPass
  intro g X
  let motifs := Order.prod ⟨_, X.baseIndex.symm⟩ ⟨_, (bitWordFinEquiv g).symm⟩
  let edges := (Order.fin (2 ^ S.portExponent)).prod (Order.fin (2 ^ S.expanderExponent))
  have hq (e : Fin (2 ^ S.portExponent) × Fin (2 ^ S.expanderExponent)) : 0 < expanderMass S.baseDegree e := by
    unfold expanderMass BlockSchedule.baseDegree
    positivity
  let parsers := fun c => refreshStateParsers X S.graph (Nat.two_pow_pos _)
    (S.port_bound.connected_and_pos S.port_order).1 B.refresh S.port_order S.degree_bounds.2
    (f ∘ Sum.inr) ((B.solution_iff f).mp hf).2 c (fun _ => (siteOrder X).restrict _)
  exact ⟨selectPass B.refresh motifs edges hq (blockDemandWidths (splitSlots X) (bitWordFinEquiv _) (splitWidths X)),
    fun c => (parsers c).order, fun c => (parsers c).read⟩

/-- All actual term and entry parsers of the fixed schedule, including
the branch-dependent inputs to its last port refresh. -/
noncomputable def blockReaders : ProcedureReaders (B.procedure f hf) (B.procedureWitnesses f hf) :=
  assembleReaders S _ _ _ _ (shrinkProcedureReaders B f hf) (refreshProcedureReaders B f hf)

end Concrete

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorExecutionLevels
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected compressor levels for the descriptor passes

The labels in this file distinguish the scheduled six-party shrinking kernels
from the expander refresh kernel. Each label indexes the actual state pass of
the selected execution. Thus a native descriptor implementation may recover
the original input state and term index by cases on the label, including after
dependent sequencing and iteration.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open Compression
open PairSimulation.LocalHistory

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)

/-- Origin of a pass in the executable compression block. -/
inductive PassOrigin : {a g b n : ℕ} → {X : State a g} → StatePass R X b n → Type 1
  | shrink (i : Fin S.steps) {g n : ℕ}
      (h : n = packingLaneBits (S.degreeExponent i.castSucc) g)
      (X : State (S.degreeExponent i.castSucc) n) : PassOrigin (B.shrinkPassAt f hf i h X)
  | refresh {g : ℕ} (X : State S.portExponent (S.portExponent + g)) :
      PassOrigin (Refresh.dyadicRefreshPass X S.graph (Nat.two_pow_pos _)
        (S.port_bound.connected_and_pos S.port_order).1 B.refresh S.port_order S.degree_bounds.2
        (f ∘ Sum.inr) ((B.solution_iff f).mp hf).2)

/-- Keep the origin of every elementary step, including on branch-dependent tails. -/
def PassOrigins {a g b n : ℕ} {X : State a g} : StateExecution R b n X → Type 1
  | .done _ => PUnit
  | .more p tail => PassOrigin B f hf p × ((i : p.step.Choice) → PassOrigins (tail i))

def bindOrigins {a g b n b' n' : ℕ} {X : State a g} (E : StateExecution R b n X)
    (next : (z : E.Choices) → StateExecution R b' n' (E.finalState z))
    (first : PassOrigins B f hf E) (rest : ∀ z, PassOrigins B f hf (next z)) :
    PassOrigins B f hf (E.bind next) := by
  induction E with
  | done => exact rest ()
  | more _ _ ih => exact ⟨first.1, fun i ↦ ih i _ (first.2 i) (fun z ↦ rest ⟨i,z⟩)⟩

variable {a b l d : ℕ} {μ : ℝ}

abbrev ProcedureOrigins (P : Procedure R a b l d μ) :=
  ∀ g n h X, PassOrigins B f hf (P.run g n h X)

def idOrigins (a : ℕ) : ProcedureOrigins B f hf (Procedure.id R a) := by
  intro g n h X
  have hn : n = g := h.trans (Nat.zero_add g)
  subst g
  exact PUnit.unit

def passOriginsOfPass {C : ℝ} (hd : 0 < d) (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (p : ∀ g (X : State a (l+g)), StatePass R X b g)
    (hc : ∀ g X (i : (p g X).step.Choice), X.positions = d * ((p g X).next i).positions)
    (he : ∀ g X (i : (p g X).step.Choice),
      ((p g X).next i).energy ≤ μ * X.energy + C * (X.positions : ℝ)^2)
    (o : ∀ g X, PassOrigin B f hf (p g X)) : ProcedureOrigins B f hf (Procedure.ofPass hd hμ hC p hc he) := by
  intro g n h X
  subst n
  exact ⟨o g X, fun _ ↦ PUnit.unit⟩

def ProcedureOrigins.seq {c l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ}
    {Q : Procedure R b c l' d' ν} (p : ProcedureOrigins B f hf P) (q : ProcedureOrigins B f hf Q) :
    ProcedureOrigins B f hf (P.seq Q) :=
  fun g n h X ↦
    let E := P.run (l'+g) n (h.trans (Nat.add_assoc l l' g)) X
    bindOrigins B f hf E _ (p _ _ _ X) (fun z ↦ q _ _ _ (E.finalState z))

def ProcedureOrigins.reindex {a' b' l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ}
    (o : ProcedureOrigins B f hf P) {ha : a = a'} {hb : b = b'} {hl : l = l'} {hd : d = d'}
    {hμ : μ = ν} : ProcedureOrigins B f hf (P.reindex ha hb hl hd hμ) := by
  subst a' b' l' d' ν
  exact o

noncomputable def shrinkOrigins (i : Fin S.steps) : ProcedureOrigins B f hf (B.shrinkProcedure f hf i) :=
  passOriginsOfPass B f hf _ _ _ _ _ _ (fun g X ↦ .shrink i (packingLaneBits_add _ g) X)

noncomputable def refreshOrigins : ProcedureOrigins B f hf (B.refreshProcedure f hf) := by
  intro g n h X
  subst n
  exact ⟨.refresh X, fun _ ↦ PUnit.unit⟩

noncomputable def prefixOrigins (j : ℕ) (hj : j ≤ S.steps) :
    ProcedureOrigins B f hf (S.shrinkPrefix (B.shrinkProcedure f hf) j hj) :=
  match j with
  | 0 => by
    rw [BlockSchedule.shrinkPrefix]
    exact ProcedureOrigins.reindex B f hf (idOrigins B f hf _)
  | j + 1 => by
    rw [BlockSchedule.shrinkPrefix]
    exact ProcedureOrigins.reindex B f hf (ProcedureOrigins.seq B f hf (prefixOrigins j (by omega))
      (ProcedureOrigins.reindex B f hf (shrinkOrigins B f hf ⟨j,hj⟩)))

noncomputable def blockOrigins : ProcedureOrigins B f hf (B.procedure f hf) := by
  unfold BlockSchedule.Templates.procedure BlockSchedule.assembleBlock
  exact ProcedureOrigins.reindex B f hf (ProcedureOrigins.seq B f hf
    (ProcedureOrigins.reindex B f hf (prefixOrigins B f hf S.steps le_rfl)) (refreshOrigins B f hf))

noncomputable def repeatOrigins (g : ℕ) : (T n : ℕ) → (h : n = T*S.laneBits+g) →
    (X : State (S.degreeExponent 0) n) →
    PassOrigins B f hf ((B.procedure f hf).repeatExecution g T n h X)
  | 0, n, h, X => idOrigins B f hf _ g n (by simpa using h) X
  | t+1, n, h, X =>
    let E := (B.procedure f hf).run (t*S.laneBits+g) n (by rw [h, Nat.succ_mul]; omega) X
    bindOrigins B f hf E _ (blockOrigins B f hf _ _ _ X) (fun z ↦ repeatOrigins g t _ rfl (E.finalState z))

/-- Identify the actual kernel at every substep of the selected compression tree. -/
noncomputable def executeOrigins {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n) (X : State (S.degreeExponent 0) n) :
    PassOrigins B f hf (B.execute f hf T h X) :=
  repeatOrigins B f hf _ T n (Nat.add_sub_of_le h).symm X

/-- One concrete level with its input graph, selected term and selector encoding. -/
structure SelectedLevel where
  /-- Base-two exponent of the graph degree entering this selected pass. -/
  inputExponent : ℕ
  /-- Number of binary lane coordinates in the input state of the selected pass. -/
  inputLanes : ℕ
  /-- Base-two exponent of the graph degree produced by the selected pass. -/
  outputExponent : ℕ
  /-- Number of binary lane coordinates remaining in the output state of this pass. -/
  outputLanes : ℕ
  /-- Compression state on which the selected pass operates. -/
  input : State inputExponent inputLanes
  /-- State transition with the specified input state and output degree and lane dimensions. -/
  pass : StatePass R input outputExponent outputLanes
  /-- Witness identifying the pass as a particular scheduled shrink or refresh. -/
  origin : PassOrigin B f hf pass
  /-- Local kernel choice taken by this execution of the pass. -/
  term : pass.step.Choice
  /-- Boolean selector encoding of the chosen term for the native descriptor workers. -/
  selector : List Bool

noncomputable def collectLevels {a g b n : ℕ} {X : State a g} :
    (E : StateExecution R b n X) → (W : E.MapWitnesses f) → ExecutionReaders E W →
      PassOrigins B f hf E → E.Choices → List (SelectedLevel B f hf)
  | .done _, _, _, _, _ => []
  | @StateExecution.more _ _ _ _ a g b' n' X p tail, W, r, o, z =>
    ⟨a,g,b',n',X,p,o.1,z.1,r.1.select.encode z.1⟩ :: collectLevels (tail z.1) (W.2 z.1) (r.2 z.1) (o.2 z.1) z.2

/-- Chronological list of the actual passes, input states, and selected terms along the given
block execution. -/
noncomputable def executeLevels {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n) (X : State (S.degreeExponent 0) n)
    (z : (B.execute f hf T h X).Choices) : List (SelectedLevel B f hf) :=
  collectLevels B f hf (B.execute f hf T h X) _
    (repeatReaders (blockReaders B f hf) _ T n (Nat.add_sub_of_le h).symm X) (executeOrigins B f hf T h X) z

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLevelCounts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizes of the actual arrays scanned at a selected compressor level

Shrinking indexes motifs by old arcs and refresh indexes motifs by port blocks.
The bounds here follow the chosen term through its original state pass. They
control the base, site, arc, motif and resulting slot scans uniformly along
the execution, as well as the largest input field of every intermediate level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open Compression PairSimulation.LocalHistory
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

/-- All degree exponents occur in a single fixed finite schedule. -/
def slotDegree (S : BlockSchedule k) : ℕ :=
  max (2 ^ S.portExponent) (Finset.univ.sup (fun i : Fin (S.steps+1) ↦ 2 ^ S.degreeExponent i))

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMFlowComplete
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovering structured traces from successful native execution

Every successful run of a linked block has a finite structured execution. The exit
receives exactly the unused fuel and branch suffix. In a standalone template the exit
is a single return instruction, so the recovered trace contains the entire event log.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k p : ℕ}

/-- Successful execution separates into a structured trace and its continuation. -/
def Exits (M : Machine w p r k) (state : Word w) (priv : Word w → Word w) (stop : Fin p)
    (a : PrimedInputRAM.Flow r k) (rs : Regs w r) (m : Memory w) (fuel : ℕ) (bits : List Bool)
    (out : Report w) : Prop :=
  ∃ es rs' m' left bs tail,
    Exec M.publicData state a rs m es rs' m' ∧ fuel = es.length + left ∧ bits = choiceBits es ++ bs ∧
    execute M.program left ⟨stop, state, rs', priv⟩ m' bs = some tail ∧ out = prependEvents es tail

theorem positive {pub : Fin k → Word w} {state : Word w} {a : PrimedInputRAM.Flow r k} {rs m es rs' m'}
    (h : Exec pub state a rs m es rs' m') : 0 < es.length := by
  induction h <;> simp_all
  all_goals omega

theorem exits_prepend {M : Machine w p r k} {state : Word w} {priv stop a b rs m fuel bits out}
    {e : Event w} (h : Exits M state priv stop b rs m fuel bits out)
    (lift : ∀ {es rs' m'}, Exec M.publicData state b rs m es rs' m' →
      Exec M.publicData state a rs m (e :: es) rs' m') :
    Exits M state priv stop a rs m (fuel+1) (choiceBits [e] ++ bits) (out.prepend e) := by
  obtain ⟨es, rs', m', left, bs, tail, hE, rfl, rfl, hrun, rfl⟩ := h
  refine ⟨e :: es, rs', m', left, bs, tail, lift hE, by simp; omega, ?_, hrun, rfl⟩
  cases e <;> simp [choiceBits]

theorem exits_seq {M : Machine w p r k} {state : Word w} {priv stop a b rs m es r₁ m₁ fuel bits out}
    (first : Exec M.publicData state a rs m es r₁ m₁) (last : Exits M state priv stop b r₁ m₁ fuel bits out) :
    Exits M state priv stop (.seq a b) rs m (es.length+fuel) (choiceBits es ++ bits) (prependEvents es out) := by
  obtain ⟨fs, r₂, m₂, left, bs, tail, hE, rfl, rfl, hrun, rfl⟩ := last
  refine ⟨es ++ fs, r₂, m₂, left, bs, tail, .seq first hE, by simp [Nat.add_assoc],
    by simp [choiceBits_append], hrun, ?_⟩
  simp [prependEvents, List.append_assoc]

theorem exits_loop {M : Machine w p r k} {state : Word w} {priv stop l q a rs m es r₁ m₁ fuel bits out}
    (ht : rs l < rs q) (first : Exec M.publicData state a rs m es r₁ m₁)
    (last : Exits M state priv stop (.whileLt l q a) r₁ m₁ fuel bits out) :
    Exits M state priv stop (.whileLt l q a) rs m (es.length+fuel+1) (choiceBits es ++ bits)
      ((prependEvents es out).prepend .tick) := by
  obtain ⟨fs, r₂, m₂, left, bs, tail, hE, rfl, rfl, hrun, rfl⟩ := last
  refine ⟨.tick :: (es ++ fs), r₂, m₂, left, bs, tail, .whileStep ht first hE, by simp; omega,
    by simp [choiceBits, choiceBits_append], hrun, ?_⟩
  simp [Report.prepend, prependEvents, List.append_assoc]

/-- Recover the structured execution from any successful entry, before the normal exit's
continuation. This applies to arbitrary linked code, even when the enclosing program has
further branches after the block. -/
theorem Linked.complete {M : Machine w p r k} {a : PrimedInputRAM.Flow r k}
    {label : a.Label → Fin p} {stop bad : Fin p} (hl : Linked M a label stop bad)
    (hb : M.code bad = .reject) (state : Word w) (priv : Word w → Word w)
    (rs : Regs w r) (m : Memory w) (fuel : ℕ) (bits : List Bool) (out : Report w)
    (h : BurstRAM.execute M.program fuel ⟨label a.entry,state,rs,priv⟩ m bits = some out) :
    Exits M state priv stop a rs m fuel bits out := by
  induction fuel using Nat.strong_induction_on generalizing a stop rs m bits out with
  | h fuel ih =>
    induction a generalizing stop rs m bits out with
    | line op =>
      cases fuel with
      | zero => contradiction
      | succ f =>
        rw [hl.execute hb state priv (f+1) _ _ _ _] at h
        simp only [run, code, Jump.run] at h
        cases he : op.effect M.publicData state rs m with
        | none => simp [he] at h
        | some z =>
          obtain ⟨e, r', m'⟩ := z
          simp only [he, Option.bind_some, Option.map_eq_some_iff] at h
          obtain ⟨t, hrun, rfl⟩ := h
          exact ⟨[e], r', m', f, bits, t, .line he, by simp [Nat.add_comm],
            by rw [line_choices he]; rfl, hrun, rfl⟩
    | seq a b ia _ =>
      obtain ⟨es, r₁, m₁, left, bs, t, he, hf, hbs, ht, hout⟩ := ia hl.seqLeft _ _ _ _ h
      have hlt : left < fuel := by have := positive he; omega
      have hr := ih left hlt hl.seqRight r₁ m₁ bs t ht
      rw [hf, hbs, hout]
      exact exits_seq he hr
    | ifEq l q a b ia ib | ifLt l q a b ia ib =>
      cases fuel with
      | zero => contradiction
      | succ f =>
        first | erw [hl.execute_ifEq state priv f rs m bits] at h
              | erw [hl.execute_ifLt state priv f rs m bits] at h
        obtain ⟨t, hrun, rfl⟩ := Option.map_eq_some_iff.mp h
        split at hrun
        · rename_i ht
          first | exact exits_prepend (ih f (by omega) hl.ifEqYes _ _ _ _ hrun) (Exec.ifEqYes ht)
                | exact exits_prepend (ih f (by omega) hl.ifLtYes _ _ _ _ hrun) (Exec.ifLtYes ht)
        · rename_i ht
          first | exact exits_prepend (ih f (by omega) hl.ifEqNo _ _ _ _ hrun) (Exec.ifEqNo ht)
                | exact exits_prepend (ih f (by omega) hl.ifLtNo _ _ _ _ hrun) (Exec.ifLtNo ht)
    | branch a b _ _ =>
      cases fuel with
      | zero => contradiction
      | succ f =>
        cases bits with
        | nil => erw [hl.execute_branch_nil state priv f rs m] at h; contradiction
        | cons bit bs =>
          erw [hl.execute_branch state priv f rs m bit bs] at h
          obtain ⟨t, hrun, rfl⟩ := Option.map_eq_some_iff.mp h
          cases bit with
          | true => exact exits_prepend (ih f (by omega) hl.branchYes _ _ _ _ hrun) Exec.branchYes
          | false => exact exits_prepend (ih f (by omega) hl.branchNo _ _ _ _ hrun) Exec.branchNo
    | whileLt l q a _ =>
      cases fuel with
      | zero => contradiction
      | succ f =>
        erw [hl.execute_whileLt state priv f rs m bits] at h
        obtain ⟨t, hrun, rfl⟩ := Option.map_eq_some_iff.mp h
        split at hrun
        · rename_i ht
          obtain ⟨es, r₁, m₁, left, bs, u, hE, hf, hbs, hu, hout⟩ := ih f (by omega) hl.loopBody _ _ _ _ hrun
          have hlt : left < f+1 := by omega
          have hr := ih left hlt hl r₁ m₁ bs u hu
          rw [hf, hbs, hout]
          exact exits_loop ht hE hr
        · rename_i ht
          exact ⟨[.tick], rs, m, f, bits, t, .whileDone ht, by simp [Nat.add_comm], rfl, hrun, rfl⟩

theorem template_exit_run (a : PrimedInputRAM.Flow r k) (result : Option (Fin r))
    (pub : Fin k → Word w) (state : Word w) (priv : Word w → Word w) (rs : Regs w r) (m : Memory w)
    (fuel : ℕ) (bits : List Bool) :
    execute ((a.template result).instantiate w pub).program fuel ⟨a.exitPC,state,rs,priv⟩ m bits =
      if fuel = 0 ∨ bits ≠ [] then none else some ⟨[], result.map rs⟩ := by
  cases fuel with
  | zero => simp [execute]
  | succ n =>
    cases result <;> cases bits <;>
      simp [execute, Machine.program, Template.instantiate, template_exit, Instr.resize, Instr.run]

/-- A standalone compiled template accepts exactly its finite `Exec` derivations with
all bits consumed, sufficient fuel for the return, and the indicated returned register.
With `result = none` the exit is an accepting halt. -/
theorem template_execute_iff (a : PrimedInputRAM.Flow r k) (result : Option (Fin r))
    (pub : Fin k → Word w) (state : Word w) (priv : Word w → Word w) (rs : Regs w r) (m : Memory w)
    (fuel : ℕ) (bits : List Bool) (out : Report w) :
    execute ((a.template result).instantiate w pub).program fuel ⟨a.pc a.entry,state,rs,priv⟩ m bits =
        some out ↔
      ∃ rs' m', Exec pub state a rs m out.events rs' m' ∧ out.result = result.map rs' ∧
        out.events.length < fuel ∧ choiceBits out.events = bits := by
  have hl := template_linked a result pub
  have hb : ((a.template result).instantiate w pub).code a.rejectPC = .reject := by
    simp [Template.instantiate, template_reject, Instr.resize]
  constructor
  · intro h
    obtain ⟨es, r₁, m₁, left, bs, tail, he, hf, hbs, ht, hout⟩ :=
      hl.complete hb state priv rs m fuel bits out h
    rw [template_exit_run] at ht
    split at ht
    · contradiction
    · rename_i hremaining
      obtain ⟨hleft, rfl⟩ := (not_or.mp hremaining).imp_right (fun h ↦ by simpa using h)
      obtain rfl := Option.some.inj ht
      subst out
      simp only [prependEvents, List.append_nil]
      exact ⟨r₁, m₁, he, rfl, by omega, by simpa using hbs.symm⟩
  · rintro ⟨r₁, m₁, he, hr, hlen, hbits⟩
    let left := fuel - out.events.length
    have hp : 0 < left := Nat.sub_pos_of_lt hlen
    calc
      _ = execute ((a.template result).instantiate w pub).program (out.events.length + left)
          ⟨a.pc a.entry,state,rs,priv⟩ m (choiceBits out.events ++ []) := by
        simp [left, Nat.add_sub_of_le hlen.le, hbits]
      _ = _ := he.execute hl hb priv left []
      _ = some out := by
        rw [template_exit_run, ite_eq_right (by simp [hp.ne']), Option.map_some]
        cases out
        simp_all [prependEvents]

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterGuessWord
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native binary-word choice subroutine

Three registers hold the partial value, the weight of the next bit, and zero.
Doubling the weight wraps to zero exactly after the last of the machine word's
bits. The eight-opcode fragment works at every word width, including zero, and
may be embedded at arbitrary program counters with an arbitrary continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter.GuessWord

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {p r k w : ℕ}

variable {M : Machine w p r k} {c c' c'' : Config w p r} {es fs : List (Event w)}

@[simp] theorem digit_true : (finTwoEquiv.symm true).val = 1 := rfl

theorem value_ofFn {z : ℕ} (f : Fin z → Bool) :
    value (List.ofFn f) = ∑ i, (finTwoEquiv.symm (f i)).val * 2 ^ i.val := by
  induction z with
  | zero => simp [value]
  | succ z ih =>
    rw [List.ofFn_succ, value, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← Nat.mul_assoc,
      ← Finset.sum_mul, Nat.mul_comm 2]

@[simp] theorem value_wordBits (v : Word w) : value (wordBits v) = v.val := by
  rw [wordBits, value_ofFn]
  exact (finFunctionFinEquiv_apply (fun i => finTwoEquiv.symm (RAMSerialization.wordBits w v i))).symm.trans
    (congrArg Fin.val ((RAMSerialization.wordBits w).symm_apply_apply v))

/-- Loop events for guessing the supplied little-endian bit sequence, including one choice per
bit and the final exit tick. -/
def events {w : ℕ} : List Bool → List (Event w)
  | [] => [.tick]
  | b :: bs => [.tick, .choice b, .tick, .tick] ++ events bs

@[simp] theorem length_events (bs : List Bool) : (events (w := w) bs).length = 4 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [events, ih]; omega

@[simp] theorem choiceBits_events (bs : List Bool) : choiceBits (events (w := w) bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [events, choiceBits] using congrArg (b :: ·) ih

end PrimedCounter.GuessWord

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

/-- Number of binary lane coordinates consumed by this pass, with zero consumption at a
terminal level. -/
def Pass.spent : Pass a b → ℕ
  | .shrink _ _ => packingLaneBits a 0
  | .refresh _ _ _ => a
  | .terminal _ => 0

/-- Vertex count, degree, lane radix, residual radix, output degree, expander degree. -/
def values (p : Pass a b) (vertices laneBits : ℕ) : Fin 6 → ℕ :=
  ![vertices, 2^a, 2^laneBits, 2^(laneBits-p.spent), 2^b, p.expanderDegree]

def fields (p : Pass a b) (vertices degree lanes : Expr) : Fin 6 → Expr :=
  ![vertices, degree, lanes, lanes.div (.lit (2^p.spent)), .lit (2^b), .lit p.expanderDegree]

def nextVertices : Pass a b → Expr
  | .shrink _ _ => (Expr.header 0).mul (.lit (2^packingTagBits (2^a)))
  | .refresh _ _ _ => (Expr.header 0).mul (.header 1)
  | .terminal _ => .header 0

/-- Read old header cells 0, 1, 3 and 4 as needed. In particular the old
output degree is the new input degree. -/
def advanceRow (p : Pass a b) (q : Pass b c) : FormulaRow 3 where
  dest := .publicWord 0
  fields := fields q (nextVertices p) (.header 4) (.header 3)

/-- Link the natural scalar count to the mathematical state selected by a real
kernel. The growth of the base is independent of all term choices. -/
def ofOrigin {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
    {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f} {l g : ℕ}
    {X : State a l} {pass : StatePass R X b g} : PassOrigin B f hf pass → Pass a b
  | .shrink i _ _ => .shrink (S.degreeExponent i.castSucc) (S.degreeExponent i.succ)
  | .refresh _ => .refresh S.portExponent (S.degreeExponent 0) S.expanderExponent

end CompressorRecords.DescriptorSpace.Scalars

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical header operands for online compressor recipes

Each recipe enters at the first level of its block. A fixed substep offset
and the runtime level stride select the input or output header. Scalar,
incidence, and scratch-array operands use the published pointer cells. The
directory holds exactly the rows visited by the calendar, which may occupy
less space than the polynomial bound reserved in the capacity calculation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.LevelFields

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

/-- Recipe expression that loads the level-header stride from the cell immediately preceding
the directory. -/
def stride := Expr.load ((Expr.publicWord 1).sub (.lit 1))
/-- Address expression for the header a fixed number of level strides after the block's entry
state. -/
def atLevel (step : ℕ) := Expr.state.add ((Expr.lit step).mul stride)
/-- Address of a field at the specified offset in a header selected relative to the block's
first level. -/
def address (step offset : ℕ) := (atLevel step).add (.lit offset)
/-- Recipe expression that loads one word from the selected level header. -/
def scalar (step offset : ℕ) := Expr.load (address step offset)
/-- Load the published pointer to one of the six incidence columns following the level's scalar
fields. -/
def incidence (shape : Shape) (step : ℕ) (c : Fin 6) := scalar step (shape.scalarFields+c.val)
/-- Load a table's published base pointer from the level header after the six incidence
pointers. -/
def table (shape : Shape) (step : ℕ) (j : Fin shape.tables) := scalar step
    (shape.scalarFields+6+j.val)

/-- Read the number of input base vertices from scalar zero of the selected level. -/
def vertices (step : ℕ) := scalar step 0
/-- Read the input slot degree from scalar one of the selected level. -/
def degree (step : ℕ) := scalar step 1
/-- Read the number of input lanes per base vertex from scalar two of the selected level. -/
def lanes (step : ℕ) := scalar step 2
/-- Read the number of residual lanes from scalar three of the selected level. -/
def residualLanes (step : ℕ) := scalar step 3
/-- Compute the level's input site count by multiplying the base-vertex count by the lanes per
vertex. -/
def sites (step : ℕ) := (vertices step).mul (lanes step)

end CompressorRecords.LevelFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveAuxiliaryHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Copy a full computed word at offset `state - pub 0` between the arrays
at `pub 1` and `pub 2`. Used for cut lengths and histogram components. -/
def copyWord : List (Op 8 3) :=
  [.stateWord 0, .publicWord 1 0, .binary .sub 2 0 1, .publicWord 3 1, .binary .add 3 3 2,
   .read 4 3, .publicWord 5 2, .binary .add 5 5 2, .write 5 4, .constant 6 1, .binary .add 7 0 6]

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

/-- Build a scheduled visit for a straight-line stack-RAM worker, with its result register,
cursor bounds, and public operands. -/
def ops {r k : ℕ} (code : List (PrimedStackRAM.Op r k)) (out : Fin r) (initial stop : Expr)
    (params : Fin k → Expr) : Visit :=
  ⟨⟨_,_,_,PrimedStackRAM.template code out⟩,initial,stop,params⟩

/-- Move a verified scratch column to the next level's published incidence directory. -/
def copy (count source dest : Expr) : Visit :=
  ops LiveAuxiliaryHeaders.copyWord 7 (.lit 0) count ![.lit 0,source,dest]

def put : List (PrimedStackRAM.Op 4 2) :=
  [.stateWord 0,.publicWord 1 0,.publicWord 2 1,.write 1 2,.constant 3 1,.binary .add 0 0 3]

/-- Publish a single fixed subdivision or header field in the current level. -/
def publish (dest value : Expr) : Visit := ops put 0 (.lit 0) (.lit 1) ![dest,value]

/-- The finite visits needed to run the initial scans once and a block of scans repeatedly,
with the level advance per block. -/
structure Script where
  /-- Number of descriptor levels advanced by each complete repetition of the block. -/
  levelsPerBlock : ℕ
  /-- The visits executed once before the first repeated block. -/
  initial : List Visit
  /-- The ordered visits that make up one repetition of the scheduled block. -/
  block : List Visit

namespace Script

variable (A : Script)

/-- Number of visit positions in the initial sequence followed by one block. -/
abbrev size := A.initial.length+A.block.length

/-- Look up a visit in the concatenated indexing of initial phases and block phases. -/
def visit (j : Fin A.size) : Visit :=
  Fin.addCases (fun i ↦ A.initial[i.val]) (fun i ↦ A.block[i.val]) j

/-- The native worker at each of the script's visit positions. -/
def catalog : Schedule.Catalog A.size := fun j ↦ (A.visit j).worker

end Script

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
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

/-- A single visit evaluating the supplied formula row at its source cursor and writing to the
destination operand. -/
def formula {g : ℕ} (row : FormulaRow g) (source dest : Expr) : Visit :=
  ⟨⟨_,_,_,row.recipe.table⟩,source,source.add (.lit 1),![dest,.lit 0,.lit 0,.lit 0,.lit 0]⟩

/-- A single visit publishing the current level's array pointers from the current and initial
level headers. -/
def heads (F : Shape) (current : Expr) : Visit :=
  ⟨DescriptorHeads.worker F,.lit 0,.lit 1,![current,firstHeader,.lit 0,.lit 0,.lit 0]⟩

/-- The source and destination may agree on the first visit of a block. The
formula row reads all six scalars before it begins the contiguous writes. -/
def update {a b c : ℕ} (p : Scalars.Pass a b) (q : Scalars.Pass b c) (source dest : Expr) : Visit :=
  formula (Scalars.advanceRow p q) source dest

/-- Start a fixed substep by installing its input metadata, then publish
terminal metadata and the incidence/record heads of the next level. -/
def substep {a b : ℕ} (F : Shape) (step : ℕ) (p : Scalars.Pass a b) : List Visit :=
  let old := atLevel step
  let next := atLevel (step+1)
  [update (.terminal a) p old old, update p (.terminal b) old next, heads F next]

@[simp] theorem substep_length {a b : ℕ} (F : Shape) (step : ℕ) (p : Scalars.Pass a b) :
    (substep F step p).length = 3 := rfl

end CompressorRecords.BlockHeaderPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The machine-word address of the start of level `i`. -/
def header (w : ℕ) (L : Layout) (i : ℕ) : Word w := (levelStart L i : Word w)
/-- Public operand bank for a scalar publisher, with the destination header in operand zero. -/
def scalarPorts (dest : Word w) : Fin 5 → Word w := ![dest,0,0,0,0]
/-- Public operand bank for the pointer publisher, carrying the destination header and the
first level header. -/
def headPorts (dest first : Word w) : Fin 5 → Word w := ![dest,first,0,0,0]

/-- Report of the native six-scalar publisher. Its result is the next cursor
relative to the supplied source, even when source and destination coincide. -/
def scalarReport (row : FormulaRow 3) (src dest : Word w) (m : Memory w) :=
  row.recipe.report (scalarPorts dest) src m

/-- The pointer publisher's report for level `i`, evaluated at cursor zero in the supplied
memory. -/
def headReport (L : Layout) (i : ℕ) (m : Memory w) :=
  (DescriptorHeads.publisher L.shape).recipe.report (headPorts (header w L i) (header w L 0)) 0 m

variable (v : SelectedLevel B f hf)

/-- Scalar formula converting the input's terminal header to the selected pass's header format. -/
def inputRow := Scalars.advanceRow (.terminal v.inputExponent) (Scalars.ofOrigin v.origin)
/-- Scalar formula advancing from the selected pass's header format to the successor's terminal
format. -/
def outputRow := Scalars.advanceRow (Scalars.ofOrigin v.origin) (.terminal v.outputExponent)

/-- Memory after relabeling the input level's scalar header in place. -/
def inputMemory (L : Layout) (i : ℕ) (m : Memory w) :=
  after m (scalarReport (inputRow v) (header w L i) (header w L i) m).events

/-- Memory after the input relabel and the publication of the successor's terminal scalars. -/
def outputMemory (L : Layout) (i j : ℕ) (m : Memory w) :=
  let m₁ := inputMemory v L i m
  after m₁ (scalarReport (outputRow v) (header w L i) (header w L j) m₁).events

/-- Memory after both scalar visits and the successor's incidence and table pointer
publication. -/
def finalMemory (L : Layout) (i j : ℕ) (m : Memory w) :=
  let m₂ := outputMemory v L i j m
  after m₂ (headReport L j m₂).events

/-- Evaluate the actual visit's operand bank and starting cursor, then enter
its native worker. All operand expressions use this visit's entry memory. -/
def rawCall (visit : BlockPlanner.Visit) (pub : Fin 5 → Word w) (state : Word w)
    (m : Memory w) (fuel : ℕ) :=
  let data := fun j ↦ (visit.params j).eval pub state m
  let M := (visit.worker.table.instantiate w data).program
  execute M fuel (M.start (visit.initial.eval pub state m)) m []

end CompressorRecords.BlockHeaderRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMChoicePrefix
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact choice streams of a burst RAM call

From fixed control and external memory, two successful streams of choices
cannot properly extend one another. The assertion is independent of their
instruction fuel. In particular, success on every bit pattern of a given
width determines the complete set of admissible streams.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*} {P : Program w C}

/-- A successful stream has no successful proper extension, even with a
different fuel allowance. Equality of streams forces equality of reports. -/
theorem execute_prefix_unique {f g : ℕ} {c : C} {m : Memory w} {bits suffix : List Bool}
    {r r' : Report w} (h : execute P f c m bits = some r)
    (h' : execute P g c m (bits ++ suffix) = some r') : suffix = [] ∧ r = r' := by
  induction f generalizing g c m bits r r' with
  | zero => simp [execute] at h
  | succ f ih =>
    cases g with
    | zero => simp [execute] at h'
    | succ g =>
      cases hs : P.step c with
      | reject => simp [execute, hs] at h
      | finish result =>
        cases bits <;> cases suffix <;> simp_all [execute]
      | branch next =>
        cases bits with
        | nil => simp [execute, hs] at h
        | cons b bs =>
          simp only [execute, hs, List.cons_append, Option.map_eq_some_iff] at h h'
          obtain ⟨s, hs, rfl⟩ := h
          obtain ⟨s', hs', rfl⟩ := h'
          obtain ⟨hz, rfl⟩ := ih hs hs'
          exact ⟨hz, rfl⟩
      | localStep next | read a next | write a v next =>
        simp only [execute, hs, Option.map_eq_some_iff] at h h'
        obtain ⟨s, hs, rfl⟩ := h
        obtain ⟨s', hs', rfl⟩ := h'
        obtain ⟨hz, rfl⟩ := ih hs hs'
        exact ⟨hz, rfl⟩

/-- If all length-`k` bit patterns return, every returning execution consumes
exactly `k` choices. Shorter patterns extend to length `k`, and longer patterns
have a prefix of that length. -/
theorem execute_length_of_complete {k f : ℕ} {c : C} {m : Memory w}
    (hfull : ∀ bs : List Bool, bs.length = k → ∃ g r', execute P g c m bs = some r')
    {bits : List Bool} {r : Report w} (h : execute P f c m bits = some r) : bits.length = k := by
  rcases (show bits.length < k ∨ bits.length = k ∨ k < bits.length by omega) with hlt | heq | hgt
  · let suffix := List.replicate (k - bits.length) false
    obtain ⟨g, r', h'⟩ := hfull (bits ++ suffix) (by simp [suffix]; omega)
    have hlen := congrArg List.length (execute_prefix_unique h h').1
    simp only [suffix, List.length_replicate, List.length_nil] at hlen
    omega
  · exact heq
  · obtain ⟨g, r', h'⟩ := hfull (bits.take k) (by simp [Nat.min_eq_left (Nat.le_of_lt hgt)])
    have ht : execute P f c m (bits.take k ++ bits.drop k) = some r := by simpa using h
    have hlen := congrArg List.length (execute_prefix_unique h' ht).1
    simp only [List.length_drop, List.length_nil] at hlen
    omega

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverting a rectangular endpoint table in external RAM

The input is indexed by ordered incidence and gives the absolute endpoint field of
that incidence. One burst call reads this field and stores the incidence index at
that field in the inverse table. An injective input can leave holes in the inverse
table. The pass preserves every hole as well as all memory outside the table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotScatter

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w n capacity : ℕ}

/-- Public words give the base of the field table and the base of the inverse table.
Register 0 is the incidence index and becomes the next call's persistent cursor. -/
def visit : List (Op 4 2) :=
  [.stateWord 0, .publicWord 1 0, .binary .add 1 1 0, .read 2 1,
   .publicWord 3 1, .binary .add 3 3 2, .write 3 0, .constant 1 1, .binary .add 0 0 1]

end CompressorRecords.SlotScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwners
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing endpoint owners in absolute field order

A genuine candidate has an edge type, an original base arc, a subdivision index,
an absolute source lane, and an endpoint side. The scan reads one selected role
from the layout table and follows it to the packed site in the original arc
record. Each missing candidate receives its own auxiliary owner. A separate
scan handles the contiguous dummy fields and uses the cyclic next-site table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Public words are the number of lanes, sum of subdivision counts, number of old
base arcs, starts of the old arc records, role table and subdivision table,
number of real endpoint owners, and start of the output. -/
def genuine : List (Op 16 8) :=
  [.stateWord 0, .constant 1 1, .constant 2 2, .binary .mod 3 0 2,
   .binary .div 4 0 2, .publicWord 5 0, .binary .mod 6 4 5, .binary .div 4 4 5,
   .publicWord 7 1, .binary .mod 8 4 7, .binary .div 4 4 7, .publicWord 7 2,
   .binary .mod 9 4 7, .binary .div 10 4 7, .binary .mul 9 9 5, .binary .add 9 9 6,
   .binary .add 11 2 2, .binary .mul 9 11 9, .publicWord 11 3, .binary .add 9 11 9,
   .publicWord 11 4, .binary .mul 12 2 10, .binary .add 12 12 3, .binary .add 12 11 12,
   .read 12 12, .binary .add 12 9 12, .read 12 12,
   .constant 13 3, .binary .add 13 9 13, .read 13 13,
   .publicWord 14 5, .binary .add 14 14 10, .read 14 14,
   .binary .add 8 8 1, .binary .div 14 14 8, .binary .div 14 14 14, .binary .mul 13 13 14,
   .binary .mul 12 2 12, .binary .add 12 12 3,
   .publicWord 15 6, .binary .add 15 15 0, .binary .sub 12 12 15,
   .binary .mul 12 13 12, .binary .add 12 15 12, .publicWord 15 7, .binary .add 15 15 0,
   .write 15 12, .binary .add 0 0 1]

/-- Dummy public words are the padding degree, cyclic next-site table start, and
start of the dummy output interval. Each dummy pass starts its cursor at zero. -/
def dummy : List (Op 8 3) :=
  [.stateWord 0, .constant 1 1, .constant 2 2, .binary .div 3 0 2, .binary .mod 4 0 2,
   .publicWord 5 0, .binary .div 3 3 5, .publicWord 5 1, .binary .add 5 5 3, .read 6 5,
   .binary .sub 6 6 3, .binary .mul 6 4 6, .binary .add 6 3 6, .binary .mul 6 2 6,
   .binary .add 6 6 4, .publicWord 7 2, .binary .add 7 7 0, .write 7 6, .binary .add 0 0 1]

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterRename
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register and public-word placement for the pair counter

The input passes and the preorder parser use their own local operand numbers.
Relabeling the operands embeds each finite block into the common auxiliary
machine. A native write to a register still has exactly the specified effect
on the embedded register file.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM

variable {r k R K w : ℕ}

/-- Relocate both operand spaces of a native instruction. -/
def renameOp (reg : Fin r → Fin R) (pub : Fin k → Fin K) : Op r k → Op R K
  | .constant dst v => .constant (reg dst) v
  | .publicWord dst i => .publicWord (reg dst) (pub i)
  | .copy dst src => .copy (reg dst) (reg src)
  | .stateWord dst => .stateWord (reg dst)
  | .binary op dst x y => .binary op (reg dst) (reg x) (reg y)
  | .read dst a => .read (reg dst) (reg a)
  | .write a s => .write (reg a) (reg s)
  | .guardEq x y => .guardEq (reg x) (reg y)
  | .guardLt x y => .guardLt (reg x) (reg y)

end PrimedCounter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPayloadWrite
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Writing the selected motif payload to descriptor memory

The incoming persistent word gives the base of a contiguous descriptor. The
admission block receives the prepared registers of the motif choice reader.
After admission, the write block copies every supply coordinate, in order,
from its retained register to an external memory word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PayloadWrite

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM
open PrimedCounter.GuessWord MotifChoiceRAM
open scoped Fin.CommRing

variable {w n p : ℕ}

/-- Replace a contiguous slice of external memory with the given words. -/
def overlay (m : Memory w) (base : ℕ) (vs : List (Word w)) : Memory w :=
  fun a => if base ≤ a then vs[a-base]?.getD (m a) else m a

@[simp] theorem overlay_nil (m : Memory w) (base : ℕ) : overlay m base [] = m := by
  funext a
  simp [overlay]

end CompressorRecords.PayloadWrite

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

/-- The fixed-width machine word used for refreshed slot addresses and widths. -/
abbrev W (bits : ℕ) := BurstRAM.Word bits

end CompressorRecords.PortRefresh.NewSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePreparation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the interval-scan workspace

The workspace consists, in order, of two totals, two incidence-count arrays
and two field-start arrays. A single clearing sweep initializes both totals
and both count arrays. Two prefix sweeps then produce the starts from the
original external width arrays. The pair records begin immediately after this
workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Clear the cell at the public base plus the persistent index, then advance. -/
def clearOps : List (Op 4 1) :=
  [.stateWord 0, .publicWord 1 0, .binary .add 1 1 0, .constant 2 0,
    .write 1 2, .constant 3 1, .binary .add 0 0 3]

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBaseScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan of packed base arcs

Each call starts at one packed base and outgoing slot. Two reads follow the
lane-zero source row to its adjacent incoming field in the inverse table.
The worker strips the incoming side and lane digits, writes the base target
and lane displacement to separate arrays, and advances its persistent cursor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotBaseScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- The public words, in order, are the degree, number of lanes, row-table base,
inverse-table base, base-target output address, and displacement output address. -/
def code : List (Op 10 6) :=
  [.stateWord 0, .publicWord 1 0, .publicWord 2 1, .constant 3 2, .constant 4 1,
   .binary .div 5 0 1, .binary .mod 6 0 1, .binary .mul 5 5 2, .binary .mul 5 5 3,
   .binary .mul 5 5 1, .binary .add 5 5 6, .publicWord 6 2, .binary .add 6 6 5, .read 5 6,
   .binary .add 5 5 4, .publicWord 6 3, .binary .add 6 6 5, .read 5 6,
   .binary .mod 6 5 1, .binary .div 5 5 1, .binary .div 5 5 3, .binary .mod 7 5 2,
   .binary .div 5 5 2, .binary .mul 5 5 1, .binary .add 5 5 6,
   .publicWord 8 4, .binary .add 8 8 0, .write 8 5,
   .publicWord 9 5, .binary .add 9 9 0, .write 9 7, .binary .add 0 0 4]

end CompressorRecords.SlotBaseScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerAux
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native initialization of the auxiliary endpoint owner tables

One eight-cell scan writes the selected layout's A, B, and D column offsets.
Another scan rotates the tag digit of each site, keeping its vertex and lane.
Both tables are produced by fixed straight-line programs, using one write per
cell and no external reads.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners.Aux

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.SurvivingSlots Slots SlotSchedule

variable {w : ℕ}

/-- The edge type has two binary digits. Its incoming end has role D precisely
when the digits differ. Its outgoing end has role D only on the last type. -/
def roleCode : List (Op 10 2) :=
  [.stateWord 0, .constant 1 1, .constant 2 2, .publicWord 3 0,
   .binary .mod 4 0 2, .binary .div 5 0 2, .binary .mod 6 5 2, .binary .div 7 5 2,
   .binary .sub 5 2 3, .binary .bitXor 8 6 7, .binary .mul 8 8 5, .binary .add 8 3 8,
   .binary .mul 6 6 5, .binary .add 6 3 6, .binary .sub 9 1 3, .binary .sub 6 6 9,
   .binary .mul 6 7 6, .binary .add 6 9 6, .binary .sub 8 8 6, .binary .mul 8 4 8,
   .binary .add 8 6 8, .publicWord 9 1, .binary .add 9 9 0, .write 9 8, .binary .add 0 0 1]

/-- Public fields give lane count, tag count and cyclic successor table start. -/
def nextCode : List (Op 9 3) :=
  [.stateWord 0, .constant 1 1, .publicWord 2 0, .publicWord 3 1,
   .binary .mod 4 0 2, .binary .div 5 0 2, .binary .mod 6 5 3, .binary .div 7 5 3,
   .binary .add 6 6 1, .binary .mod 6 6 3, .binary .mul 7 7 3, .binary .add 7 7 6,
   .binary .mul 7 7 2, .binary .add 7 7 4, .publicWord 8 2, .binary .add 8 8 0,
   .write 8 7, .binary .add 0 0 1]

end CompressorRecords.SlotOwners.Aux

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationFinalBits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.NetworkKernel.History.branchChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.NetworkKernel.Term.pushChoice_exponents _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan of the final arc bits

After the compression descriptors have supplied the total width, the burst
starts at the exclusive upper address of the final bit array. Each data call
decrements this cursor, makes one binary choice, writes its value at the new
cursor and returns that cursor. The lower address is fixed public data, so
the same instruction table works for every selection of compression terms.
The reads at the two incident positions use the same prefix-sum address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.FinalBits

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM
open scoped Fin.CommRing

variable {w p r k : ℕ} {M : Machine w p r k} {pc : Fin 10 → Fin p}
  {reg : Fin 2 ↪ Fin r} {base : Fin k} {done : Fin p}

/-- Report of one bit call. -/
def bitReport (a : Word w) (b : Bool) : Report w :=
  ⟨[.tick, .tick, .tick, .tick, .tick, .choice b, .tick, .write a (encodeBit w b)], some a⟩

@[simp] theorem bitReport_probes (a : Word w) (b : Bool) : (bitReport a b).probes = 1 := rfl

@[simp] theorem bitReport_result (a : Word w) (b : Bool) : (bitReport a b).result = some a := rfl

@[simp] theorem bitReport_memory (a : Word w) (b : Bool) (m : Memory w) :
    after m (bitReport a b).events = writeMemory m a (encodeBit w b) := rfl

variable {E : ℕ} (width : Fin E → ℕ)

/-- Splitting the scan into its arc words, including the unique empty word
for every zero-width arc. -/
def arcWords : (Fin (∑ e, width e) → Bool) ≃ ((e : Fin E) → Fin (width e) → Bool) where
  toFun f e j := f (index width e j)
  invFun z i :=
    let p := (finSigmaFinEquiv (n := width)).symm i
    z p.1 p.2
  left_inv f := by funext i; simp [index]
  right_inv z := by
    funext e j
    exact congrArg (fun p : (e : Fin E) × Fin (width e) ↦ z p.1 p.2)
      ((finSigmaFinEquiv (n := width)).symm_apply_apply ⟨e,j⟩)

variable (N : NetworkKernel.Network) (number : N.Edge ≃ Fin E)
  (encode : ∀ e, N.Payload e ≃ (Fin (width (number e)) → Bool))

/-- A scan assignment is precisely a payload assignment to the edges of the
network in the contraction formula. Parallel arcs keep distinct numbers. -/
def payloads : (Fin (∑ e, width e) → Bool) ≃ ((e : N.Edge) → N.Payload e) :=
  (arcWords width).trans ((Equiv.piCongrLeft' (fun e ↦ Fin (width e) → Bool) number.symm).trans
    (Equiv.piCongrRight fun e ↦ (encode e).symm))

@[simp] theorem payloads_bit (f : Fin (∑ e, width e) → Bool) (e : N.Edge) (j : Fin (width
    (number e))) :
    encode e (payloads width N number encode f e) j = f (index width (number e) j) := by
  change encode e ((encode e).symm _) j = _
  rw [Equiv.apply_symm_apply]
  rfl

end PairSimulation.FinalBits

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalStageSize
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor storage along the compression schedule

The descriptor arena begins with the cursor input sites, followed by one row
for every output site of every selected elementary pass. The selected pass
origins identify those counts with the actual shrink and refresh outputs.
Neither pass increases the number of sites.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open NetworkKernel LocalHistory Compression CompressorRecords

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}

open Classical in
noncomputable def placementLayer {N : Network} (t : Term A N) (old : Order N.Site)
    (next : Order t.output.Site) : Layer :=
  ⟨next.length, fun i =>
    let children := old.restrict (fun u => next.entries i = t.place u)
    List.ofFn fun j => (old.entries.symm (children.entries j).val).val⟩

open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

variable {k : Type*} [Field k] {S : BlockSchedule k} (B : S.Templates)
variable (f : B.Entry → A) (hf : B.IsSolution f)

/-- Read the actual placement of this scheduled term in increasing old-site
order for each output position. -/
noncomputable def levelLayer (v : SelectedLevel B f hf) : Layer :=
  placementLayer (v.pass.step.term v.term) (siteOrder v.input)
    ((v.pass.output_eq v.term).symm ▸ siteOrder (v.pass.next v.term))

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadata
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the DFS descriptor and prefix of a compressor substep

The planner emits three one-call rows. The first worker copies twelve
computed operands into the input graph header. The other two workers set
the next graph's DFS layer base and producing role. The native writer
reads its public operand bank before its first external store.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockMetadata

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe RowRecipe DescriptorSpace BlockPlanner LevelFields
open scoped Fin.CommRing

/-- Substep-specific child placement columns and the exclusive child capacity. -/
structure Fields where
  /-- Expression for the number of sites produced by the selected pass. -/
  newSites : Expr
  /-- Expression for the base of the column mapping old site identifiers to their owners. -/
  owner : Expr
  /-- Expression for the base of the child-count column, indexed by new site identifier. -/
  count : Expr
  /-- Expression for the base of the rows listing each new site's old children. -/
  row : Expr
  /-- Expression for the number of child identifiers reserved per placement row. -/
  cap : Expr

/-- Refresh placement is a bijection. Its owner, count, and unique-child
columns are three consecutive site-sized intervals. -/
def Fields.refresh (step : ℕ) (table4 : Expr) : Fields :=
  let count := table4.add (sites step)
  ⟨sites step,table4,count,count.add (sites step),.lit 1⟩

/-- Expression reading the input length from word 29 of the first level header. -/
def lengthWord : Expr := .load (BlockHeaderPlan.firstHeader.add (.lit 29))

/-- Header offsets 15 through 26 in the order consumed by the DFS handler. -/
def fieldExprs (F : Shape) (step recordLimit slotDegree : ℕ) (v : Fields) : Fin 12 → Expr :=
  ![.lit (recordLimit+2),degree step,lengthWord,
    ((Expr.lit (2*slotDegree)).mul lengthWord).add (.lit 1),
    incidence F step 4,incidence F step 5,sites step,
    v.newSites,v.owner,v.count,v.row,v.cap]

/-- Advance the DFS row base by the current site count times the reserved row stride. -/
def nextBase (step recordLimit : ℕ) : Expr :=
  (scalar step 14).add ((Expr.lit (recordLimit+2)).mul (sites step))

/-- Destination followed by the twelve evaluated operands. -/
def writer : Recipe 13 13 9 where
  lines := (List.finRange 13).map fun j ↦ ⟨j,.publicWord j⟩
  dest := 0
  tag := 1
  start := 2
  stop := 3
  params := fun j ↦ j.succ.succ.succ.succ

/-- The visit that writes the twelve traversal metadata operands starting at offset 15 of the
input header. -/
def current (F : Shape) (step recordLimit slotDegree : ℕ) (v : Fields) : Visit :=
  ⟨⟨_,_,_,writer.table⟩,.lit 0,.lit 1,Fin.cons (address step 15) (fieldExprs F step recordLimit slotDegree v)⟩

/-- The visit that stores the computed DFS row base at offset 14 of the successor header. -/
def outputBase (step recordLimit : ℕ) : Visit :=
  BlockPlanner.publish (address (step+1) 14) (nextBase step recordLimit)

/-- The visit that stores the producing pass's role tag at offset 27 of the successor header. -/
def outputRole (step : ℕ) (role : Role) : Visit :=
  BlockPlanner.publish (address (step+1) 27) (.lit role.code)

/-- Publish the input level's traversal metadata, then the successor's row base and role tag. -/
def visits (F : Shape) (step recordLimit slotDegree : ℕ) (role : Role) (v : Fields) : List Visit :=
  [current F step recordLimit slotDegree v, outputBase step recordLimit, outputRole step role]

@[simp] theorem visits_length (F : Shape) (step recordLimit slotDegree : ℕ) (role : Role) (v : Fields) :
    (visits F step recordLimit slotDegree role v).length = 3 := rfl

variable {w : ℕ}

open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (storeLog)

/-- The source relation retains the actual public bank, input cursor and
individual native budget of each visit. -/
def Source (pub : Fin 5 → Word w) (s : Word w) (visit : Visit) (m : Memory w) (rs : List (Report w)) :=
  ∃ (fuel : ℕ) (rep : Report w), rs = [rep] ∧ 0 < fuel ∧ fuel ≤ 42 ∧ rep.result = some 1 ∧
    BlockHeaderRun.rawCall visit pub s m fuel = some rep

open PairSimulation.TraversalRoles PairSimulation.TraversalRows

end CompressorRecords.BlockMetadata

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshLevelRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Dynamic values obtained from the current level header or its inputs. -/
structure Input where
  /-- Expression for the first word of the refresh level's allocation. -/
  start : Expr
  /-- Expression for the number of base vertices in the incoming network. -/
  vertices : Expr
  /-- Expression for the number of residual lanes after the port bits have been split off. -/
  lanes : Expr
  /-- Expression for the head of the incoming state's base outgoing incidence column. -/
  oldOut : Expr
  /-- Expression for the head of the incoming state's lane-shift column. -/
  oldShift : Expr
  /-- Expression for the head of the incoming state's wire-width column. -/
  oldWidth : Expr

variable (s : Shape) (I : Input)

/-- Expression counting base-vertex, promoted-port and residual-lane triples. -/
def sites := (I.vertices.mul (.lit s.ports)).mul I.lanes
/-- Expression counting base-vertex and residual-lane pairs, one per motif-term record. -/
def blocks := I.vertices.mul I.lanes
/-- Expression counting one old port segment per port at every promoted site. -/
def segments := (sites s I).mul (.lit s.ports)
/-- Expression counting all output incidence slots over the promoted sites. -/
def capacity := (sites s I).mul (.lit s.degree)
/-- Head of the dense demand table, following the seven segment-sized scratch columns. -/
def demandStart := I.start.add ((Expr.lit 7).mul (segments s I))
/-- Head of the strided term records, following all blocks' demand ties. -/
def termStart := (demandStart s I).add ((blocks I).mul (.lit s.ties))
/-- Head of the supply table, following the block term records. -/
def supplyStart := (termStart s I).add ((blocks I).mul (.lit s.stride))
/-- Head of the expander target-port table, following the site-by-expander-slot supply table. -/
def targetPort := (supplyStart s I).add ((sites s I).mul (.lit s.dH))
/-- Head of the expander reverse-slot table, immediately after the target-port table. -/
def reverseSlot := (targetPort s I).add ((Expr.lit s.ports).mul (.lit s.dH))
/-- Head of the refreshed incidence output, immediately after the expander reverse-slot table. -/
def outputStart := (reverseSlot s I).add ((Expr.lit s.ports).mul (.lit s.dH))
/-- Base address expression for the indexed output column, spaced by the full incidence
capacity. -/
def column (i : Fin 6) := (outputStart s I).add ((Expr.lit i.val).mul (capacity s I))

open MotifConversion

end CompressorRecords.PortRefresh.LevelRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveNominations
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native binary nominations in a first-half live group

Section 14.1 guesses exactly `2r` little-endian bits per production label.
This fixed RAM call takes the bit count and destination base as public words.
Its persistent state indexes the component. It writes one word and returns
the next component index. The same control works for any nomination width
that fits a RAM word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveNominations

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM PrimedInputRAM
open scoped Fin.CommRing

def setup : Flow 8 2 :=
  .seq (.line (.constant 0 0)) <| .seq (.line (.constant 1 1)) <| .seq (.line (.constant 2 0)) <|
  .seq (.line (.publicWord 3 0)) (.line (.constant 4 1))

def bitBody : Flow 8 2 :=
  .seq (.branch (.line (.binary .add 0 0 1)) (.line (.copy 0 0))) <|
  .seq (.line (.binary .add 1 1 1)) (.line (.binary .add 2 2 4))

def loop : Flow 8 2 := .whileLt 2 3 bitBody

def finish : Flow 8 2 :=
  .seq (.line (.stateWord 5)) <| .seq (.line (.publicWord 6 1)) <|
  .seq (.line (.binary .add 6 6 5)) <| .seq (.line (.write 6 0)) (.line (.binary .add 7 5 4))

/-- Registers 0, 1 and 2 accumulate the value, bit weight and iteration count. -/
def flow : Flow 8 2 := .seq setup (.seq loop finish)

variable {w b : ℕ}

/-- The nomination worker's public bit count and base address for the per-label output words. -/
def data (b : ℕ) (base : Word w) : Fin 2 → Word w := ![Fin.ofNat _ b, base]

/-- The instantiated burst program that guesses a label's bits, stores the nominated word, and
returns the next label cursor. -/
def program (b : ℕ) (base : Word w) :=
  ((flow.template (some 7)).instantiate w (data b base)).program

def regsAfterSetup (pub : Fin 2 → Word w) (s : Regs w 8) :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update s (0 : Fin 8) 0) 1 1) 2 0) 3 (pub 0)) 4 1

def advance (s : Regs w 8) (v : Bool) :=
  Function.update (Function.update (Function.update s (0 : Fin 8)
    (if v then s 0 + s 1 else s 0)) 1 (s 1 + s 1)) 2 (s 2 + s 4)

def regsAfterFinish (s : Regs w 8) (st base : Word w) :=
  Function.update (Function.update (Function.update s (5 : Fin 8) st) 6 (base+st)) 7 (st+s 4)

def bitEvents (v : Bool) : List (Event w) := [.choice v, .tick, .tick, .tick]

def loopEvents : List Bool → List (Event w)
  | [] => [.tick]
  | v :: vs => .tick :: (bitEvents v ++ loopEvents vs)

theorem setup_exec (pub : Fin 2 → Word w) (st : Word w) (s : Regs w 8) (m : Memory w) :
    Flow.Exec pub st setup s m (List.replicate 5 .tick) (regsAfterSetup pub s) m :=
  (Flow.once_sound pub st false setup s m rfl).1

theorem body_exec (pub : Fin 2 → Word w) (st : Word w) (s : Regs w 8) (m : Memory w)
    (v : Bool) : Flow.Exec pub st bitBody s m (bitEvents v) (advance s v) m := by
  apply (Flow.once_sound pub st v bitBody s m ?_).1
  cases v <;> rfl

theorem finish_exec (pub : Fin 2 → Word w) (st : Word w) (s : Regs w 8) (m : Memory w) :
    Flow.Exec pub st finish s m [.tick,.tick,.tick,.write (pub 1 + st) (s 0),.tick]
      (regsAfterFinish s st (pub 1)) (writeMemory m (pub 1 + st) (s 0)) := by
  apply (Flow.once_sound pub st false finish s m ?_).1
  simp (config := { decide := true }) [finish, Flow.once, Op.effect, Function.update,
    regsAfterFinish, show BinaryOp.add.eval = (· + · : Word w → Word w → Word w) from rfl]

theorem loop_exec (pub : Fin 2 → Word w) (st : Word w) (m : Memory w) (vs : List Bool)
    (s : Regs w 8) (hone : s 4 = 1) (hlen : (s 2).val + vs.length = (s 3).val) :
    ∃ out, Flow.Exec pub st loop s m (loopEvents vs) out m ∧
      out 0 = s 0 + s 1 * (PrimedCounter.GuessWord.value vs : Word w) ∧ out 4 = 1 := by
  induction vs generalizing s with
  | nil =>
    refine ⟨s, Flow.Exec.whileDone ?_, ?_, hone⟩
    · change ¬ (s 2).val < (s 3).val
      simp only [List.length_nil, Nat.add_zero] at hlen
      omega
    · simp [PrimedCounter.GuessWord.value]
  | cons v vs ih =>
    let s' := advance s v
    have h₂ : (s' 2).val = (s 2).val+1 := by
      change (s 2 + s 4).val = _
      rw [hone]
      apply Fin.val_add_one_of_lt'
      have := (s 3).isLt
      simp only [List.length_cons] at hlen
      omega
    have h₃ : s' 3 = s 3 := rfl
    have h₄ : s' 4 = 1 := hone
    obtain ⟨u, hu, hv, hlast⟩ := ih s' h₄ (by rw [h₂, h₃]; simpa [Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hlen)
    have ht : s 2 < s 3 := by change (s 2).val < (s 3).val; simp only [List.length_cons] at hlen; omega
    refine ⟨u, Flow.Exec.whileStep ht (body_exec pub st s m v) hu, ?_, hlast⟩
    rw [hv]
    cases v <;> simp [s', advance, PrimedCounter.GuessWord.value, Function.update] <;> ring

def resultEvents (base st v : Word w) (bits : List Bool) : List (Event w) :=
  List.replicate 5 .tick ++ (loopEvents bits ++ [.tick,.tick,.tick,.write (base+st) v,.tick])

theorem loop_cost (vs : List Bool) :
    (loopEvents (w := w) vs).length = 5 * vs.length + 1 ∧
    choiceBits (loopEvents (w := w) vs) = vs ∧ countProbes (loopEvents (w := w) vs) = 0 := by
  induction vs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v vs ih =>
    simp only [loopEvents, bitEvents, List.cons_append, List.nil_append, List.length_cons,
      choiceBits, countProbes, ih.1, ih.2.1, ih.2.2, Nat.mul_succ]
    exact ⟨trivial, trivial, trivial⟩

theorem loop_after (vs : List Bool) (m : Memory w) : after m (loopEvents vs) = m := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact ih

theorem probe_append (xs ys : List (Event w)) :
    countProbes (xs ++ ys) = countProbes xs + countProbes ys := by
  induction xs with
  | nil => simp [countProbes]
  | cons e xs ih => cases e <;> simp [countProbes, ih, Nat.add_assoc]

theorem result_cost (base st v : Word w) (bs : List Bool) :
    (resultEvents base st v bs).length = 5 * bs.length + 11 ∧
    countProbes (resultEvents base st v bs) = 1 ∧ choiceBits (resultEvents base st v bs) = bs := by
  obtain ⟨hl,hb,hp⟩ := loop_cost (w := w) bs
  simp only [resultEvents, List.length_append, List.length_replicate, hl, List.length_cons,
    List.length_nil, probe_append, Flow.choiceBits_append, hp, hb]
  exact ⟨by omega, rfl, by simp [choiceBits, List.replicate_succ]⟩

theorem result_after (base st v : Word w) (bs : List Bool) (m : Memory w) :
    after m (resultEvents base st v bs) = writeMemory m (base+st) v := by
  change after m (loopEvents bs ++ [.tick,.tick,.tick,.write (base+st) v,.tick]) = _
  rw [after, List.foldl_append, show (loopEvents bs).foldl update m = m from loop_after bs m]
  rfl

/-- The native microcall has exactly one write. Its binary choices are precisely
the bits of the nominated component, even when it has leading zeros. -/
theorem component_native (hb : b ≤ w) (base state : Word w) (m : Memory w) (v : Word b) :
    ∃ es, execute (program b base) (5*b+12) ((program b base).start state) m (wordBits v) =
        some ⟨es, some (state+1)⟩ ∧
      after m es = writeMemory m (base+state) (Fin.ofNat (2^w) v.val) ∧
      es.length = 5*b+11 ∧ countProbes es = 1 ∧ choiceBits es = wordBits v := by
  let pub := data b base
  let rs := regsAfterSetup pub (fun _ => 0)
  have hfit : b < 2^w := hb.trans_lt (Nat.lt_pow_self (by decide))
  have hlen : (rs 2).val + (wordBits v).length = (rs 3).val := by
    change 0 + (wordBits v).length = b % 2^w
    rw [Nat.mod_eq_of_lt hfit, length_wordBits, Nat.zero_add]
  obtain ⟨out, hloop, hval, hone⟩ := loop_exec pub state m (wordBits v) rs rfl hlen
  have hv : out 0 = Fin.ofNat (2^w) v.val := by
    rw [hval, PrimedCounter.GuessWord.value_wordBits]
    change 0 + 1 * (v.val : Word w) = _
    simp
  let es := resultEvents base state (Fin.ofNat _ v.val) (wordBits v)
  obtain ⟨hl, hp, hc⟩ := result_cost base state (Fin.ofNat _ v.val) (wordBits v)
  rw [length_wordBits] at hl
  refine ⟨es, ?_, result_after .., hl, hp, hc⟩
  apply (Flow.template_execute_iff flow (some 7) pub state (fun _ => 0) (fun _ => 0) m _ _ _).2
  refine ⟨regsAfterFinish out state base, writeMemory m (base+state) (Fin.ofNat _ v.val),
    ?_, ?_, ?_, hc⟩
  · have exec := Flow.Exec.seq (setup_exec pub state (fun _ => 0) m)
      (Flow.Exec.seq hloop (finish_exec pub state out m))
    simpa only [hv, es, resultEvents, flow, show pub 1 = base from rfl] using exec
  · change some (state + 1) = some (state + out 4)
    rw [hone]
  · change es.length < 5*b+12
    change es.length = _ at hl
    omega

theorem word_of_bits (bs : List Bool) (h : bs.length = b) : ∃ v : Word b, bs = wordBits v := by
  subst b
  refine ⟨(RAMSerialization.wordBits bs.length).symm bs.get, ?_⟩
  simp [wordBits]

/-- Every successful call consumes exactly one fixed-width component and has
its specified memory effect, for any amount of interpreter fuel. -/
theorem component_only (hb : b ≤ w) (base state : Word w) (m : Memory w) {fuel : ℕ}
    {bs : List Bool} {r : Report w}
    (hr : execute (program b base) fuel ((program b base).start state) m bs = some r) :
    ∃ v : Word b, bs = wordBits v ∧ r.result = some (state+1) ∧
      after m r.events = writeMemory m (base+state) (Fin.ofNat (2^w) v.val) ∧
      r.events.length = 5*b+11 ∧ countProbes r.events = 1 ∧ choiceBits r.events = bs := by
  have hfull (xs : List Bool) (hx : xs.length = b) : ∃ f t,
      execute (program b base) f ((program b base).start state) m xs = some t := by
    obtain ⟨v, rfl⟩ := word_of_bits xs hx
    obtain ⟨es, h, _⟩ := component_native hb base state m v
    exact ⟨_, _, h⟩
  obtain ⟨v, rfl⟩ := word_of_bits bs (execute_length_of_complete hfull hr)
  obtain ⟨es, h, hm, hl, hp, hc⟩ := component_native hb base state m v
  have he := (execute_prefix_unique hr (suffix := []) (by simpa using h)).2
  subst r
  exact ⟨v, rfl, rfl, hm, hl, hp, hc⟩

end LiveNominations

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveNominationSweep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological RAM calls for the nominated histogram

The first-half groups in §14.1 guess one fixed-width word for each production
label. The persistent cursor runs in increasing label order. The calls consume
exactly the row-major binary encoding of the histogram and store its entries
in the contiguous array beginning at the public base address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveNominations

open BurstRAM PrimedInputRAM
open scoped Fin.CommRing

variable {w b T : ℕ}

/-- One little-endian binary choice list per production label. -/
def calls (μ : Fin T → Word b) : List (List Bool) := List.ofFn fun i => wordBits (μ i)

/-- Contents of the histogram area after the last component call. -/
def stored (base : Word w) (fit : base.val + T ≤ 2 ^ w) (μ : Fin T → Word b) (m : Memory w) :
    Memory w := store (scratchAddress base.val fit) (fun i => Fin.ofNat _ (μ i).val) (List.finRange T) m

theorem base_add_cursor (base : Word w) (fit : base.val + T ≤ 2 ^ w) (i : Fin T) :
    base + (i.val : Word w) = scratchAddress base.val fit i := by
  have ha := (Nat.add_lt_add_left i.isLt base.val).trans_le fit
  have hv : ((i.val : Word w) : ℕ) = i.val := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  apply Fin.ext
  rw [Fin.val_add_eq_of_add_lt (by simpa only [hv] using ha), hv]
  rfl

theorem run_cells {C : Type*} (P : Program w C) (fuel steps : ℕ)
    (base : Word w) (fit : base.val + T ≤ 2 ^ w) (μ : Fin T → Word b)
    (hstep : ∀ (i : Fin T) (m : Memory w), ∃ es,
      execute P fuel (P.start (i.val : Word w)) m (wordBits (μ i)) = some ⟨es, some ((i.val : Word w) + 1)⟩ ∧
      after m es = writeMemory m (base + (i.val : Word w)) (Fin.ofNat _ (μ i).val) ∧
      es.length = steps ∧ countProbes es = 1)
    (cells : List (Fin T)) (start : ℕ) (hc : cells.map Fin.val = List.range' start cells.length)
    (m : Memory w) : ∃ rs,
      runSegment P fuel (some (start : Word w)) m (cells.map fun i => wordBits (μ i)) = some rs ∧
      endState (some (start : Word w)) rs = some ((start + cells.length : ℕ) : Word w) ∧
      after m (eventLog rs) = store (scratchAddress base.val fit) (fun i => Fin.ofNat _ (μ i).val) cells m ∧
      rs.length = cells.length ∧ ∀ r ∈ rs, r.events.length = steps ∧ countProbes r.events = 1 := by
  induction cells generalizing m start with
  | nil => exact ⟨[], rfl, rfl, rfl, rfl, by simp⟩
  | cons i cells ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hc
    obtain ⟨rfl, aligned⟩ := hc
    obtain ⟨es, he, hm, hl, hp⟩ := hstep i m
    rw [base_add_cursor base fit i] at hm
    obtain ⟨rs, hr, hend, hmem, hlen, hcost⟩ := ih (i.val + 1) aligned (after m es)
    refine ⟨⟨es, some ((i.val : Word w) + 1)⟩ :: rs, ?_, ?_, ?_, by simp [hlen], ?_⟩
    · simp only [List.map_cons, runSegment, he, ← Nat.cast_one (R := Word w), ← Nat.cast_add]
      rw [hr]
      rfl
    · simpa [endState, Nat.add_assoc, Nat.add_comm 1] using hend
    · change after m (es ++ eventLog rs) = store _ _ cells (writeMemory m _ _)
      rw [← hm]
      simpa [after] using hmem
    · intro r h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨hl, hp⟩
      · exact hcost r h

theorem all_words_of_run {C : Type*} {P : Program w C} {fuel : ℕ}
    (hword : ∀ (s : Word w) (m : Memory w) bs r,
      execute P fuel (P.start s) m bs = some r → ∃ v : Word b, bs = wordBits v)
    {initial : Option (Word w)} {m : Memory w} {bs : List (List Bool)} {rs : List (Report w)}
    (hr : runSegment P fuel initial m bs = some rs) :
    ∀ digits ∈ bs, ∃ v : Word b, digits = wordBits v := by
  induction bs generalizing initial m rs with
  | nil => simp
  | cons digits bs ih =>
    cases initial with
    | none => simp [runSegment] at hr
    | some s =>
      cases h : execute P fuel (P.start s) m digits with
      | none => simp [runSegment, h] at hr
      | some r =>
        simp only [runSegment, h, Option.map_eq_some_iff] at hr
        obtain ⟨ts, ht, _⟩ := hr
        exact List.forall_mem_cons.mpr ⟨hword s m digits r h, ih ht⟩

theorem wordBits_injective : Function.Injective (wordBits (w := b)) :=
  List.ofFn_injective.comp (RAMSerialization.wordBits b).injective

/-- Run all nominations with reset private registers at each call, preserving the external
memory and advancing the cursor. At `T = 2^w` the final word is zero modulo `2^w`. -/
theorem sweep_native (hb : b ≤ w) (base : Word w) (fit : base.val + T ≤ 2 ^ w)
    (μ : Fin T → Word b) (m : Memory w) : ∃ rs,
      runSegment (program b base) (5*b+12) (some 0) m (calls μ) = some rs ∧
      endState (some 0) rs = some (T : Word w) ∧ after m (eventLog rs) = stored base fit μ m ∧
      rs.length = T ∧ ∀ r ∈ rs, r.events.length = 5*b+11 ∧ countProbes r.events = 1 := by
  have h := run_cells (program b base) (5*b+12) (5*b+11) base fit μ (fun i mem => by
    obtain ⟨es, he, hm, hl, hp, _⟩ := component_native hb base (i.val : Word w) mem (μ i)
    exact ⟨es, he, hm, hl, hp⟩) (List.finRange T) 0 (finRange_aligned T) m
  simpa only [calls, List.ofFn_eq_map, stored, Nat.cast_zero, List.length_finRange, Nat.zero_add] using h

/-- Native paths of the nomination phase, with one call per production label. -/
abbrev SweepPaths (T b : ℕ) (base : Word w) (m : Memory w) :=
  {bs : List (List Bool) // bs.length = T ∧
    ∃ rs, runSegment (program b base) (5*b+12) (some 0) m bs = some rs}

/-- Every binary path of the required number of calls is the unique encoding of a histogram. -/
noncomputable def sweepEquiv (hb : b ≤ w) (base : Word w) (fit : base.val + T ≤ 2 ^ w)
    (m : Memory w) : (Fin T → Word b) ≃ SweepPaths T b base m := by
  let encode (μ : Fin T → Word b) : SweepPaths T b base m := ⟨calls μ, by simp [calls], by
    obtain ⟨rs, hr, _⟩ := sweep_native hb base fit μ m
    exact ⟨rs, hr⟩⟩
  apply Equiv.ofBijective encode
  constructor
  · intro μ ν he
    have h : (fun i => wordBits (μ i)) = (fun i => wordBits (ν i)) :=
      List.ofFn_inj.mp (congrArg Subtype.val he)
    exact funext fun i => wordBits_injective (congrFun h i)
  · rintro ⟨bs, hT, rs, hr⟩
    have all := all_words_of_run (b := b) (fun s mem ds r hd => by
      obtain ⟨v, hv, _⟩ := component_only hb base s mem hd
      exact ⟨v, hv⟩) hr
    subst T
    choose μ hμ using fun i : Fin bs.length => all bs[i] (List.getElem_mem i.isLt)
    refine ⟨μ, Subtype.ext ?_⟩
    change List.ofFn (fun i => wordBits (μ i)) = bs
    simp_rw [← hμ]
    exact List.ofFn_getElem

@[simp] theorem sweepEquiv_apply (hb : b ≤ w) (base : Word w) (fit : base.val + T ≤ 2 ^ w)
    (m : Memory w) (μ : Fin T → Word b) : (sweepEquiv hb base fit m μ).val = calls μ := rfl

end LiveNominations

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_InitialHeader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing the level-zero header of the formula graph -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence

open VPVNP Compression CompressorRecords DescriptorSpace BurstRAM BlockHeaderRun
open scoped Classical Fin.CommRing
noncomputable section

/-- The six scalar cells and three retained startup bounds are immediately
followed, after the fixed scalar reservation, by the two pointer banks. -/
def headerValue (L : Layout) (a g r n j : ℕ) : ℕ :=
  if j < 6 then Scalars.values (.terminal a) (vertices g r) g (Fin.ofNat 6 j)
  else if j = 14 then endAddress L
  else if j = 28 then L.levels
  else if j = 29 then n
  else if j < L.shape.scalarFields then 0
  else if j < L.shape.scalarFields+6 then incidenceStart L 0+(j-L.shape.scalarFields)*rows a g r
  else arrayBase L 0+(j-(L.shape.scalarFields+6))*tableWords L

def levelMemory {w : ℕ} (L : Layout) (a g r n : ℕ) (m : Memory w) : Memory w :=
  install a g r (incidenceStart L 0) fun x =>
    if levelStart L 0 ≤ x ∧ x < incidenceStart L 0 then
      CursorRAM.encode w (headerValue L a g r n (x-levelStart L 0))
    else m x

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HeaderProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time numeric reads of the entire initial graph memory -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence

open VPVNP Compression CompressorRecords DescriptorSpace
open IntegerMultiplication Code Carry Staff Strip
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence (chooseEq)
open scoped Classical
noncomputable section

variable {I : Type} {ρ : Regime I}

/-- Selection among fixed, possibly input-dependent numeric fields. -/
theorem selectField {d : ℕ} (j : I → Fin d) (index : Figure ρ (fun i => (j i).val))
    {f : Fin d → I → ℕ} (fields : ∀ c, Figure ρ (f c)) : Figure ρ (fun i => f (j i) i) := by
  have scan (cs : List (Fin d)) : Figure ρ (fun i => if j i ∈ cs then f (j i) i else 0) := by
    induction cs with
    | nil => simpa using (Figure.natural (r:=ρ) 0)
    | cons c cs ih =>
      have h := chooseEq index (Figure.natural c.val) (fields c) ih
      convert h using 1
      all_goals try with_reducible_and_instances rfl
      funext i
      by_cases eq : j i = c
      · simp [eq]
      · simp [eq,show (j i).val ≠ c.val from fun q => eq (Fin.ext q)]
  simpa using scan (List.finRange d)

theorem addressed {g r j c : I → ℕ} (a : ℕ) (hg : Realizes ρ g) (hr : Realizes ρ r)
    (hc : Figure ρ c) (hj : Figure ρ j) :
    Figure ρ (fun i => column a (g i) (r i) (Fin.ofNat 6 (c i)) (j i)) := by
  obtain ⟨word,data,eq⟩ := hj
  apply selectField (f:=fun t i => column a (g i) (r i) t (j i)) (fun i => Fin.ofNat 6 (c i)) (hc.modded (Figure.natural 6))
  intro t
  obtain ⟨read,prog,spec⟩ := column_program a t
  refine ⟨_,(Regime.Has.pair hg (Regime.Has.pair hr data)).thenDo prog,?_⟩
  intro i
  simpa only [Function.comp_apply,tally_length,eq] using spec (tally (g i),tally (r i),word i)

variable {a : ℕ} {g r w n x : I → ℕ} {L : I → Layout}

theorem rowsFigure (hg : Realizes ρ g) (hr : Realizes ρ r) :
    Figure ρ (fun i => rows a (g i) (r i)) :=
  let V := ((Figure.natural 2).multiplied ((Figure.of_spoken hg).added
    ((Figure.of_spoken hr).added (Figure.natural 2)))).subtracted (Figure.natural 2)
  (((V.added (Figure.natural 2)).multiplied ((Figure.natural 2).repeated hg)).multiplied (Figure.natural _))

theorem verticesFigure (hg : Realizes ρ g) (hr : Realizes ρ r) :
    Figure ρ (fun i => vertices (g i) (r i)) :=
  ((((Figure.natural 2).multiplied ((Figure.of_spoken hg).added
    ((Figure.of_spoken hr).added (Figure.natural 2)))).subtracted (Figure.natural 2)).added (Figure.natural 2))

/-- Evaluate the layout header scalars and then the incidence contents or
the inherited memory at an arbitrary address. Address arithmetic uses
ordinary binary magnitudes. Only the returned word is truncated. -/
theorem level_program (a : ℕ) (hg : Realizes ρ g) (hr : Realizes ρ r) (hw : Realizes ρ w)
    (hn : Figure ρ n) (hx : Figure ρ x) (m : ∀ i, BurstRAM.Memory (w i))
    (old : Figure ρ (fun i => (m i (x i)).val))
    (head : Figure ρ (fun i => levelStart (L i) 0))
    (start : Figure ρ (fun i => incidenceStart (L i) 0))
    (arena : Figure ρ (fun i => endAddress (L i)))
    (levels : Figure ρ (fun i => (L i).levels))
    (fields : Figure ρ (fun i => (L i).shape.scalarFields))
    (arrays : Figure ρ (fun i => arrayBase (L i) 0))
    (tableSize : Figure ρ (fun i => tableWords (L i))) :
    Figure ρ (fun i => (levelMemory (L i) a (g i) (r i) (n i) (m i) (x i)).val) := by
  let N := rowsFigure (a:=a) hg hr
  let idx := hx.subtracted head
  let diff := hx.subtracted start
  let row := diff.modded N
  let col := diff.quotients N
  let modulus := (Figure.natural 2).repeated hw
  let endCols := start.added ((Figure.natural 6).multiplied N)
  let six := Figure.natural (r:=ρ) 6
  let zero := Figure.natural (r:=ρ) 0
  have value (c : Fin 6) : Figure ρ (fun i => Scalars.values (.terminal a) (vertices (g i) (r i)) (g i) c) := by
    fin_cases c
    · exact verticesFigure hg hr
    · exact Figure.natural _
    · exact (Figure.natural 2).repeated hg
    · simpa [Scalars.values,Scalars.Pass.spent] using (Figure.natural 2).repeated hg
    · exact Figure.natural _
    · exact zero
  have scalar := selectField (fun i => Fin.ofNat 6 (x i-levelStart (L i) 0)) (idx.modded six) value
  let cf := fields.added six
  let colHead := start.added ((idx.subtracted fields).multiplied N)
  let tabHead := arrays.added ((idx.subtracted cf).multiplied tableSize)
  let rest := zero.variant (colHead.variant tabHead (idx.compare_ cf)) (idx.compare_ fields)
  let startup := chooseEq idx (Figure.natural 14) arena (chooseEq idx (Figure.natural 28) levels
    (chooseEq idx (Figure.natural 29) hn rest))
  have header : Figure ρ (fun i => headerValue (L i) a (g i) (r i) (n i) (x i-levelStart (L i) 0)) :=
    scalar.variant startup (idx.compare_ six)
  let hword := header.modded modulus
  let iword := (addressed a hg hr col row).modded modulus
  have solution := old.variant ((hword.variant (iword.variant old (hx.compare_ endCols)) (hx.compare_ start)))
    (hx.compare_ head)
  convert solution using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  simp only [levelMemory,install]
  have order : levelStart (L i) 0 ≤ incidenceStart (L i) 0 := Nat.le_add_right ..
  split_ifs <;> first | rfl | omega

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- The mutable word for an indexed vertex. -/
def label (i : Fin N) : Word w := Fin.ofNat _ (L.origin + i.val)

/-- The descriptor for cursor `k`. After the last visit this is the return cursor. -/
def base (k : ℕ) : Word w := Fin.ofNat _ (L.origin + N + k * (2 + width))

@[simp] theorem label_val (i : Fin N) : (L.label i).val = L.origin + i.val :=
  Nat.mod_eq_of_lt (by have := L.fits; have := i.isLt; omega)

/-- Natural start of the following region, reserved for fixed graph data. -/
def limit : ℕ := L.origin + N + N * (2 + width)

/-- The full descriptor, with the next pointer present also at the last vertex. -/
def record (ptrs : Fin N → List (Word w)) (i : Fin N) : List (Word w) :=
  L.label i :: L.base (i.val + 1) :: ptrs i

/-- Assemble the fixed-stride descriptor directory over the supplied memory.
The mutable assignment region starts at zero. Addresses beyond the table
retain their initial values, including fixed displacement operands. -/
def initialMemory (ptrs : Fin N → List (Word w)) (outside : Memory w) : Memory w := fun z ↦
  if z < L.origin then outside z else if z < L.origin + N then 0 else
    let off := z - (L.origin + N)
    let row := off / (2 + width)
    if h : row < N then ((L.record ptrs ⟨row, h⟩)[off % (2 + width)]?).getD 0 else outside z

@[simp] theorem initialMemory_label_offset (ptrs : Fin N → List (Word w)) (outside : Memory w)
    (i : Fin N) : L.initialMemory ptrs outside (L.origin + i.val) = 0 := by
  simp [initialMemory, Nat.add_lt_add_left i.isLt, Nat.not_lt.mpr (Nat.le_add_right ..)]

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

def loadControls (d : ℕ) : List (Op 13 (d+1)) :=
  [.stateWord 0, .constant 11 1, .constant 12 0] ++
    ([2,3,4,5,6,7,8,9] : List (Fin 13)).flatMap fun dst =>
      [.read dst 12, .binary .add 12 12 11]

def putHeader (d : ℕ) : List (Op 13 (d+1)) :=
  [.binary .mul 10 0 9, .binary .add 1 8 10, .binary .add 10 6 0, .constant 12 0,
   .write 10 12, .write 1 10, .binary .add 10 1 9, .binary .add 1 1 11, .write 1 10, .binary .add 1 1 11]

def nextVertex (d : ℕ) : List (Op 13 (d+1)) := [.constant 11 1, .binary .add 0 0 11]

/-- The shared record writer runs once the eight controls occupy registers 2 through 9. -/
def prepareBody (rows : OperandRows d) : List (Op 13 (d+1)) :=
  putHeader d ++ initRows rows ++ nextVertex d

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing the greedy directory in external memory

After the first `k` calls, the first `k` mutable labels and the first `k`
records agree with the complete directory. The remaining words still have
their original values. In particular, each call sees the original control
words and both directed mate arrays.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.WalkLayout

open BurstRAM BurstRAM.PrivateRAM Compression Compression.SlotGraph

variable {w N width d : ℕ} {V C : Type*}
variable (L : WalkLayout w N width)

/-- Memory after installing the first `k` indexed vertices. -/
def prefixMemory (ptrs : Fin N → List (Word w)) (outside : Memory w) (k : ℕ) : Memory w :=
  fun z ↦ if (L.origin ≤ z ∧ z < L.origin + k) ∨
      (L.origin + N ≤ z ∧ z < L.origin + N + k * (2 + width))
    then L.initialMemory ptrs outside z else outside z

@[simp] theorem prefixMemory_zero (ptrs : Fin N → List (Word w)) (outside : Memory w) :
    L.prefixMemory ptrs outside 0 = outside := by
  funext z
  simp [prefixMemory]

end CompressorRecords.Greedy.WalkLayout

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

def loadControls (d : ℕ) : List (Op 13 ((d+1)+8)) :=
  [.stateWord 0, .constant 11 1,
   .publicWord 2 ((0 : Fin 8).natAdd (d+1)), .publicWord 3 ((1 : Fin 8).natAdd (d+1)),
   .publicWord 4 ((2 : Fin 8).natAdd (d+1)), .publicWord 5 ((3 : Fin 8).natAdd (d+1)),
   .publicWord 6 ((4 : Fin 8).natAdd (d+1)), .publicWord 7 ((5 : Fin 8).natAdd (d+1)),
   .publicWord 8 ((6 : Fin 8).natAdd (d+1)), .publicWord 9 ((7 : Fin 8).natAdd (d+1))]

/-- Preparation instructions that load the relocated controls before running the greedy record
builder. -/
def prepareCode (rows : OperandRows d) : List (Op 13 ((d+1)+8)) :=
  loadControls d ++ (prepareBody rows).map (PrimedCounter.renameOp id (Fin.castAdd 8))

/-- Schedulable pass that builds the relocated greedy records and returns its cursor in
register zero. -/
abbrev preparePass (rows : OperandRows d) : Schedule.Pass := ⟨_,_,_,template (prepareCode rows) 0⟩

open scoped Fin.CommRing

end CompressorRecords.Greedy.Relocated

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedyLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- The bounded layout of the greedy color walk, with room for the two directed incidences at
each slot. -/
def colorLayout (w origin n a : ℕ) (room : greedyStop origin n a < 2 ^ w) : WalkLayout w n (2 * 2 ^ a) :=
  ⟨colorBase origin, by change offsetBase origin n a ≤ 2 ^ w; have := bounds origin n a; omega⟩

/-- The bounded layout of the greedy offset walk, using its four tag-count groups per work row. -/
def tagLayout (w origin n a : ℕ) (room : greedyStop origin n a < 2 ^ w) :
    WalkLayout w n (4 * WalkLayout.tagCount (2 ^ a)) :=
  ⟨offsetBase origin n a, by change shiftBase origin n a ≤ 2 ^ w; have := bounds origin n a; omega⟩

@[simp] theorem color_limit (w origin n a : ℕ) (h : greedyStop origin n a < 2 ^ w) :
    (colorLayout w origin n a h).limit = offsetBase origin n a := rfl

@[simp] theorem tag_limit (w origin n a : ℕ) (h : greedyStop origin n a < 2 ^ w) :
    (tagLayout w origin n a h).limit = shiftBase origin n a := rfl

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

/-- Read one base port's displacement, divide out its residual lane, write the remaining low
tag bits, and advance the port cursor. -/
def extractOps : List (Op 4 5) :=
  [.stateWord 0, .publicWord 1 0, .binary .add 1 1 0, .read 2 1,
   .publicWord 3 3, .binary .div 2 2 3, .publicWord 3 4, .binary .mod 2 2 3,
   .publicWord 1 1, .binary .add 1 1 0, .write 1 2, .constant 3 1, .binary .add 0 0 3]

/-- Write zero to the operand cell used for absent tag increments and set the return cursor to
one. -/
def zeroOps : List (Op 4 5) :=
  [.publicWord 1 2, .constant 2 0, .write 1 2, .constant 0 1]

/-- The scheduled worker that extracts one tag increment from the displacement column per call. -/
abbrev extractPass : Schedule.Pass := ⟨_, _, _, template extractOps 0⟩
/-- The scheduled worker that initializes the absent-increment operand after the tag extraction
scan. -/
abbrev zeroPass : Schedule.Pass := ⟨_, _, _, template zeroOps 0⟩

end CompressorRecords.ShrinkTagColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyLevelPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

def firstRecord (step : ℕ) (labels : Expr) := labels.add (LevelFields.vertices step)
def recordsEnd (step width : ℕ) (labels : Expr) :=
  (firstRecord step labels).add ((LevelFields.vertices step).mul (.lit (2 + width)))

/-- Starting address of the tag-label arena, immediately following the color labels and
records. -/
def offsetBase (step a : ℕ) (origin : Expr) := recordsEnd step (2 * 2 ^ a) origin
/-- Starting address of the extracted shifts, immediately following the tag labels and records. -/
def shiftBase (step a : ℕ) (origin : Expr) :=
  recordsEnd step (4 * WalkLayout.tagCount (2 ^ a)) (offsetBase step a origin)
/-- Address of the shared zero word following all per-port shifts. -/
def zeroAddress (step a : ℕ) (origin : Expr) :=
  (shiftBase step a origin).add ((LevelFields.vertices step).mul (LevelFields.degree step))

def controls (shape : DescriptorSpace.Shape) (step width : ℕ)
    (displacements labels zero : Expr) : Fin 8 → Expr :=
  ![LevelFields.degree step, LevelFields.incidence shape step 0, LevelFields.incidence shape step 1,
    displacements, labels, zero, firstRecord step labels, .lit (2 + width)]

def prepare {d : ℕ} (shape : DescriptorSpace.Shape) (step width : ℕ)
    (rows : OperandRows d) (displacements labels zero : Expr) : Visit :=
  ⟨Relocated.preparePass rows, .lit 0, LevelFields.vertices step,
    Fin.addCases (fun i ↦ .lit i.val) (controls shape step width displacements labels zero)⟩

def read (step arity tests width : ℕ) (labels : Expr) : Visit :=
  ops (visitCode arity tests) 4 (firstRecord step labels) (recordsEnd step width labels) Fin.elim0

/-- Calendar visit that prepares the color-test operand records for every base vertex. -/
def colorPrepare (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) : Visit :=
  prepare shape step (2 * 2 ^ a) (colorOperandRows (2 ^ a)) (LevelFields.incidence shape step 2)
    origin (zeroAddress step a origin)

/-- Calendar visit that scans the prepared color records to assign the greedy color labels. -/
def colorRead (step a : ℕ) (origin : Expr) : Visit := read step 1 (2 * 2 ^ a) (2 * 2 ^ a) origin

/-- Calendar visit that prepares the four-operand tag tests from the extracted shifts and label
tables. -/
def tagPrepare (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) : Visit :=
  prepare shape step (4 * WalkLayout.tagCount (2 ^ a)) (tagOperandRows (2 ^ a))
    (shiftBase step a origin) (offsetBase step a origin) (zeroAddress step a origin)

/-- Calendar visit that scans the prepared tag records to assign the greedy tag labels. -/
def tagRead (step a : ℕ) (origin : Expr) : Visit :=
  read step 4 (WalkLayout.tagCount (2 ^ a)) (4 * WalkLayout.tagCount (2 ^ a)) (offsetBase step a origin)

/-- The four greedy walk visits in order, preparing and scanning colors before preparing and
scanning tags. -/
def walkVisits (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) : List Visit :=
  [colorPrepare shape step a origin, colorRead step a origin,
   tagPrepare shape step a origin, tagRead step a origin]

def projectionParams (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) : Fin 5 → Expr :=
  ![LevelFields.incidence shape step 2, shiftBase step a origin, zeroAddress step a origin,
    LevelFields.residualLanes step, .lit (2 ^ Shrink.J a)]

/-- Calendar visit that projects the old incidence shifts into the scratch shift column, one
row per base port. -/
def extractShifts (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) : Visit :=
  ⟨ShrinkTagColumn.extractPass, .lit 0, (LevelFields.vertices step).mul (LevelFields.degree step),
    projectionParams shape step a origin⟩

/-- Single-row visit that initializes the shared zero cell used by the greedy walks. -/
def publishZero (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) : Visit :=
  ⟨ShrinkTagColumn.zeroPass, .lit 0, .lit 1, projectionParams shape step a origin⟩

/-- Project the displacement and install the zero operand before preparing either directory. -/
def visits (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) : List Visit :=
  extractShifts shape step a origin :: publishZero shape step a origin :: walkVisits shape step a origin

@[simp] theorem visits_length (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) :
    (visits shape step a origin).length = 6 := rfl

end CompressorRecords.GreedyLevelPlan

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

/-- Number of CD pieces per bundle, used as the common row capacity for motif and thick-wire
buckets. -/
abbrev cap (a : ℕ) := pieceCount (2^a) (Shrink.colors a)

end CompressorRecords.ShrinkRankSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding base incidence into the actual slot columns

The forward scan reads the base mate and the source arc's displacement. The
reverse scan first recovers the source from the inverse base permutation and
then reads that source's displacement. In both directions the lane changes by
one native XOR, since binary-vector translations are their own inverses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotIncidencePass

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression

variable {w a l : ℕ}

/-- Public words are the degree, lane count, base permutation, displacement,
and actual incidence output heads. The persistent word is the actual port. -/
def visit (reverse : Bool) : List (Op 9 5) :=
  [.stateWord 0, .publicWord 1 0, .publicWord 2 1,
   .binary .div 3 0 1, .binary .mod 4 0 1, .binary .div 5 3 2,
   .binary .mul 5 5 1, .binary .add 5 5 4, .binary .mod 3 3 2,
   .publicWord 6 2, .binary .add 6 6 5, .read 6 6,
   .publicWord 7 3, .binary .add 7 7 (if reverse then 6 else 5), .read 7 7,
   .binary .bitXor 3 3 7, .binary .div 8 6 1, .binary .mul 8 8 2, .binary .add 8 8 3,
   .binary .mul 8 8 1, .binary .mod 4 6 1, .binary .add 8 8 4,
   .publicWord 7 4, .binary .add 7 7 0, .write 7 8, .constant 7 1, .binary .add 0 0 7]

end CompressorRecords.SlotIncidencePass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotLevelRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native row planners for the five shrinking slot passes

The template fixes the degree, consumed colors, tag count and subdivisions
for this substep. The planner reads the current base and residual lane counts,
the heads of the selected input tables, and the start of scratch space. It
computes each pass's exclusive stop and every address in its public bank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotLevel.Recipe

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe
open scoped Fin.CommRing
open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotOwners

/-- Current level counts and physical heads. The role table contains the
eight entries materialized for the chosen layout. -/
structure Inputs where
  /-- Planner expression yielding the current number of base vertices. -/
  bases : Expr
  /-- Planner expression yielding the number of residual lanes per packed base. -/
  lanes : Expr
  /-- Planner expression locating the selected old arc records with their role sites and CD
  flags. -/
  oldArc : Expr
  /-- Planner expression locating the chosen layout's eight endpoint role selectors. -/
  role : Expr
  /-- Planner expression locating the published subdivision counts for the four edge types. -/
  subdivisions : Expr
  /-- Planner expression locating the cyclic site successor table used by dummy slots. -/
  nextSite : Expr
  /-- Planner expression yielding the first fresh address for the slot directory. -/
  scratch : Expr

variable {w : ℕ}

/-- Compile only the level-dependent arithmetic. Subtraction, division and
exponentiation inside template constants take place when building the fixed program. -/
def counts (T : Template) (I : Inputs) : Counts Expr :=
  let sites := I.bases.mul ((.lit T.tags : Expr).mul I.lanes)
  let oldBaseArcs := I.bases.mul (.lit (T.tags * (T.oldDegree * (2 ^ T.colors * T.oldDegree))))
  let pad := Expr.lit (T.newDegree - survivingDegree T.oldDegree T.colors T.subdivisions)
  let keys := (.lit 4 : Expr).mul (oldBaseArcs.mul (.lit (∑ t, T.subdivisions t)))
  let genuineArcs := keys.mul I.lanes
  let dummyArcs := sites.mul pad
  let fields := (genuineArcs.add dummyArcs).mul (.lit 2)
  let owners := sites.mul (.lit 2)
  let baseArcs := (I.bases.mul (.lit T.tags)).mul (.lit T.newDegree)
  let rows := (I.scratch.add fields).add (owners.add fields)
  let inverse := rows.add ((owners.add fields).mul (.lit T.newDegree))
  let targets := inverse.add fields
  let shifts := targets.add baseArcs
  ⟨sites,pad,oldBaseArcs,genuineArcs,genuineArcs.mul (.lit 2),dummyArcs.mul (.lit 2),
    fields,owners,baseArcs,rows,inverse,targets,shifts,shifts.add baseArcs⟩

/-- Planner expression for the selected slot worker's exclusive cursor bound. -/
def stop (T : Template) (I : Inputs) : SlotLevel.Phase → Expr
  | .genuineOwners => (counts T I).genuine
  | .dummyOwners => (counts T I).dummy
  | .appendFields => (counts T I).fields
  | .invertFields => (counts T I).owners.mul (.lit T.newDegree)
  | .baseMatching => (counts T I).baseArcs

/-- Public parameter expressions for the selected worker, in the order of its native parameter
bank. -/
def params (T : Template) (I : Inputs) : (p : SlotLevel.Phase) → Fin (arity p) → Expr
  | .genuineOwners => ![I.lanes, .lit (∑ t, T.subdivisions t), (counts T I).oldBaseArcs,
      I.oldArc, I.role, I.subdivisions, (counts T I).owners, I.scratch]
  | .dummyOwners => ![(counts T I).pad, I.nextSite, I.scratch.add (counts T I).genuine]
  | .appendFields =>
    let c := counts T I
    ![c.fields, I.scratch, c.owners.add c.fields, I.scratch.add c.fields, .lit T.newDegree, c.rows]
  | .invertFields => ![(counts T I).rows, (counts T I).inverse]
  | .baseMatching =>
    let c := counts T I
    ![.lit T.newDegree, I.lanes, c.rows, c.inverse, c.targets, c.shifts]

end CompressorRecords.SlotLevel.Recipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOutputRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Planning the shrinking output columns

The base inverse, two actual incidence permutations, and width column are
allocated immediately after the sorted slot directory. Their native planner
rows are computed from the selected level's counts and heads. Only the width
worker also reads the head of the already materialized split-width input.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Recipe

open SlotLevel.Recipe PhaseRecipe BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

/-- Native expressions for the additional addresses and the shared lane-slot count. -/
structure Columns where
  /-- Planner expression for the number of actual outgoing ports, the common length of the two
  mate columns and the width column. -/
  count : Expr
  /-- Planner expression for the start of the inverse base-matching column following the base
  displacement column. -/
  baseInverse : Expr
  /-- Planner expression for the start of the actual forward mate column. -/
  actualOut : Expr
  /-- Planner expression for the start of the actual inverse mate column. -/
  actualIn : Expr
  /-- Planner expression for the start of the actual outgoing-width column. -/
  width : Expr
  /-- Planner expression for the first free address after the last output column. -/
  finish : Expr

/-- Derive the output count and column boundaries from the current slot level's computed
dimensions and stop address. -/
def columns (T : SlotLevel.Recipe.Template) (I : Inputs) : Columns :=
  let c := counts T I
  let count := c.sites.mul (.lit T.newDegree)
  let out := c.stopAddress.add c.baseArcs
  let incoming := out.add count
  let width := incoming.add count
  ⟨count,c.stopAddress,out,incoming,width,width.add count⟩

variable {w : ℕ} (T : SlotLevel.Recipe.Template) (I : Inputs) (split : Expr)
variable {pub : Fin 5 → Word w} {state : Word w} {m : Memory w} {bases lanes : ℕ} {h : SlotLevel.Heads}

/-- All six heads in the order used by the next level's incidence header. -/
def columnHeads : Fin 6 → Expr :=
  let c := counts T I
  let col := columns T I
  ![c.targets, col.baseInverse, c.shifts, col.actualOut, col.actualIn, col.width]

/-- Construct the cursor-stop expression for a base inverse, actual mate, or width scan. -/
def stop : Phase → Expr
  | .baseInverse => (counts T I).baseArcs
  | .actualOut | .actualIn | .widths => (columns T I).count

def actualParams (reverse : Bool) : Fin 5 → Expr :=
  let c := counts T I
  let col := columns T I
  ![.lit T.newDegree, I.lanes, if reverse then col.baseInverse else c.targets, c.shifts,
    if reverse then col.actualIn else col.actualOut]

/-- Construct the ordered parameter expressions for one output worker from the level inputs
and, for widths, the split table head. -/
def params : (p : Phase) → Fin (arity p) → Expr
  | .baseInverse => ![(counts T I).targets, (columns T I).baseInverse]
  | .actualOut => actualParams T I false
  | .actualIn => actualParams T I true
  | .widths =>
    let c := counts T I
    ![.lit T.newDegree, I.lanes, .lit (∑ t, T.subdivisions t), c.oldBaseArcs, c.genuineArcs,
      c.rows, split, (columns T I).width]

end CompressorRecords.ShrinkSlots.Recipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing widths in canonical outgoing-port order

Look up an outgoing slot's absolute field in the sorted incidence row. Its
numeric arc identifier identifies the old arc, role edge and subdivision.
Read the corresponding split-width cell. A dummy uses a masked zero offset
and writes zero independently of the value read there.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotWidthScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Public words give the degree, lane count, total subdivisions, old-base arc
count, genuine address-space size and the row, split-width and output heads. -/
def visit : List (Op 12 8) :=
  [.stateWord 0, .constant 1 1, .constant 2 2, .publicWord 3 0,
   .binary .div 4 0 3, .binary .mul 4 4 2, .binary .mul 4 4 3, .binary .mod 5 0 3,
   .binary .add 4 4 5, .publicWord 5 5, .binary .add 4 5 4, .read 4 4, .binary .div 4 4 2,
   .publicWord 5 4, .binary .add 6 4 1, .binary .div 5 5 6, .binary .div 5 5 5,
   .publicWord 6 1, .publicWord 7 2, .publicWord 8 3,
   .binary .mod 9 4 6, .binary .div 4 4 6, .binary .mod 10 4 7, .binary .div 4 4 7,
   .binary .mod 11 4 8, .binary .div 4 4 8, .binary .mul 11 11 6, .binary .add 11 11 9,
   .binary .add 9 2 2, .binary .mul 11 11 9, .binary .add 11 11 4,
   .binary .mul 11 11 7, .binary .add 11 11 10, .binary .mul 11 5 11,
   .publicWord 4 6, .binary .add 11 4 11, .read 11 11, .binary .mul 11 5 11,
   .publicWord 4 7, .binary .add 4 4 0, .write 4 11, .binary .add 0 0 1]

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The chronological shrinking slot program

Four fixed writes install the subdivision counts. Two scans prepare the
selected role and cyclic successor tables, and one clears the append counters.
Five sorted-slot scans and four output scans fill the six incidence columns.
Finally the program copies these columns, at their own base or lane-slot
lengths, into the following level's canonical incidence arrays.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM PhaseRecipe BlockPlanner
open scoped Fin.CommRing

/-- Runtime expressions for the graph dimensions and table heads needed by the shrinking slot
recipes. -/
abbrev Inputs := SlotLevel.Recipe.Inputs

def coreOps : (p : SlotLevel.Phase) → Expr → (Fin (SlotLevel.arity p) → Expr) → Visit
  | .genuineOwners => ops SlotOwners.genuine 0 (.lit 0)
  | .dummyOwners => ops SlotOwners.dummy 0 (.lit 0)
  | .appendFields => ops collectPreimage 3 (.lit 0)
  | .invertFields => ops SlotScatter.visit 0 (.lit 0)
  | .baseMatching => ops SlotBaseScan.code 0 (.lit 0)

def outputOps : (p : ShrinkSlots.Recipe.Phase) → Expr → (Fin (ShrinkSlots.Recipe.arity p) → Expr) → Visit
  | .baseInverse => ops SlotScatter.visit 0 (.lit 0)
  | .actualOut => ops (SlotIncidencePass.visit false) 0 (.lit 0)
  | .actualIn => ops (SlotIncidencePass.visit true) 0 (.lit 0)
  | .widths => ops SlotWidthScan.visit 0 (.lit 0)

/-- Build the visit for a slot-core phase using its phase-specific stop bound and public
operand expressions. -/
def core (T : Template) (I : Inputs) (p : SlotLevel.Phase) : Visit :=
  coreOps p (SlotLevel.Recipe.stop T I p) (SlotLevel.Recipe.params T I p)

/-- Build the visit for an output incidence phase, supplying the split-width head along with
its derived operands. -/
def output (T : Template) (I : Inputs) (split : Expr) (p : ShrinkSlots.Recipe.Phase) : Visit :=
  outputOps p (ShrinkSlots.Recipe.stop T I p) (ShrinkSlots.Recipe.params T I split p)

/-- Publish one role's fixed subdivision count in the runtime subdivision table. -/
def subdivision (T : Template) (I : Inputs) (i : Fin 4) : Visit :=
  publish (I.subdivisions.add (.lit i.val)) (.lit (T.subdivisions i))

/-- The eight-row pass that publishes the role lookup for the selected layout side. -/
def roles (I : Inputs) (layout : Expr) : Visit :=
  ops SlotOwners.Aux.roleCode 0 (.lit 0) (.lit 8) ![layout,I.role]

/-- The pass that fills the cyclic successor-site table from the lane and tag counts. -/
def cyclic (T : Template) (I : Inputs) : Visit :=
  ops SlotOwners.Aux.nextCode 0 (.lit 0) (SlotLevel.Recipe.counts T I).sites ![I.lanes,.lit T.tags,I.nextSite]

/-- The unused owners have append counters too. Clear their cells and the real
owners' cells before the uninterrupted five scans. -/
def clear (T : Template) (I : Inputs) : Visit :=
  let c := SlotLevel.Recipe.counts T I
  ops SliceRAM.clearOps 0 (.lit 0) (c.owners.add c.fields) (fun _ ↦ I.scratch.add c.fields)

/-- Expressions for the six constructed incidence-column heads used as sources of the final
copy passes. -/
def sourceHeads (T : Template) (I : Inputs) := ShrinkSlots.Recipe.columnHeads T I

/-- The number of cells to copy for a column, using the base-arc count for the first three
columns and the actual port count for the last three. -/
def columnCount (T : Template) (I : Inputs) (c : Fin 6) :=
  if c.val < 3 then (SlotLevel.Recipe.counts T I).baseArcs else (ShrinkSlots.Recipe.columns T I).count

/-- Copy a completed incidence column from the shrinking slot arena to the canonical head
published by the next level. -/
def copyColumn (T : Template) (I : Inputs) (shape : DescriptorSpace.Shape) (step : ℕ) (c : Fin 6) : Visit :=
  copy (columnCount T I c) (sourceHeads T I c) (LevelFields.incidence shape (step+1) c)

/-- The list itself fixes the order of the native workers. Expression evaluation
supplies the current heads, selected layout and split-width input at runtime. -/
def visits (T : Template) (I : Inputs) (layout split : Expr) (shape : DescriptorSpace.Shape) (step : ℕ) :
    List Visit :=
  List.ofFn (subdivision T I) ++ [roles I layout, cyclic T I, clear T I,
    core T I .genuineOwners, core T I .dummyOwners, core T I .appendFields, core T I .invertFields,
    core T I .baseMatching, output T I split .baseInverse, output T I split .actualOut,
    output T I split .actualIn, output T I split .widths] ++ List.ofFn (copyColumn T I shape step)

@[simp] theorem visits_length (T : Template) (I : Inputs) (layout split : Expr) (shape : DescriptorSpace.Shape)
    (step : ℕ) : (visits T I layout split shape step).length = 22 := by simp [visits]

end CompressorRecords.ShrinkSlotPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshBlockPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The degree-refresh phase list of a fixed compressor block

All phases share the same runtime input and allocation formulas. The
finite graph fixes each ROM pair and each local expander slot in the
program text. Six final scans copy the verified output columns to the
published incidence heads for the next level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshBlockPlan

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open PhaseRecipe BlockPlanner DescriptorSpace LevelFields
open PortRefresh LevelRecipe

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- Computes the refresh dimensions from the block schedule and template, including the tie
count, term-record stride and selector width. -/
def shape : LevelRecipe.Shape :=
  ⟨S.portExponent,S.degreeExponent 0,2^S.expanderExponent,Fintype.card (Tie (2^S.portExponent)),
    2+(2^S.portExponent)*(2^S.expanderExponent),B.refresh.selectorBits⟩

/-- Reads the arena start, vertex and residual-lane counts, and old incidence heads from the
specified descriptor level. -/
def input (F : DescriptorSpace.Shape) (step : ℕ) (arena : Fin F.tables) : LevelRecipe.Input :=
  ⟨table F step arena,vertices step,residualLanes step,incidence F step 0,incidence F step
    2,incidence F step 5⟩

/-- Computes the copy length for a refreshed incidence column, counting base slots for columns
zero through two and actual slots for columns three through five. -/
def columnCount (I : LevelRecipe.Input) (c : Fin 6) : Expr :=
  if c.val < 3 then (I.vertices.mul (.lit (shape B).ports)).mul (.lit (shape B).degree)
  else capacity (shape B) I

end CompressorRecords.RefreshBlockPlan

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Three public array bases, each with a unit stride. -/
def code : List (Op 4 3) :=
  [.stateWord 0,.constant 1 1,
   .publicWord 2 0,.binary .add 2 2 0,.write 2 0,
   .publicWord 2 1,.binary .add 2 2 0,.write 2 1,
   .publicWord 2 2,.binary .add 2 2 0,.write 2 0,
   .binary .add 0 0 1]

/-- Scheduled worker that writes one promoted site's owner, singleton preimage length and child
identifier from its cursor. -/
def worker : Schedule.Pass := ⟨_,_,_,template code 0⟩

end CompressorRecords.RefreshPlacement

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkLevelSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Per-position words for the six greedy scans, old placement and both dense rank/width banks. -/
def inputRate (a : ℕ) :=
  let d := 2^a
  11+10*d+4*Greedy.WalkLayout.tagCount d+10*d*ShrinkRankSpace.cap a

/-- Per-old-position space bound through the term descriptors, allowing for the input
workspace, two demand words per motif and a descriptor of the given stride. -/
def termRate (a stride : ℕ) := inputRate a + (2+stride)*(2^a*ShrinkRankSpace.cap a)

/-- Per-position capacity of the separate AB interval banks. -/
def abRate (a : ℕ) := 2^a*IndexedStarts.capacity (2^(Shrink.colors a)*2^a/4) (ShrinkRankSpace.cap a)

/-- Total number of subdivisions over the four supply types for a shrink from degree exponent
`a` to exponent `b`. -/
def subdivisionSum (a b : ℕ) :=
  ∑ t, subdivisions (2^a) (Shrink.colors a) (2^b) t

/-- Width and interval banks of the four surviving supply roles. -/
def survivingRate (a b : ℕ) :=
  let d := 2^a
  let S := subdivisionSum a b
  4*d*S+4*d*ShrinkRankSpace.cap a*(5+7*S)

/-- Slot inputs, counters, sorted owner rows, inversion and six output incidence columns. -/
def slotRate (a b : ℕ) :=
  let d := 2^a
  let c := Shrink.colors a
  let k := 4*d*(2^c*d)*subdivisionSum a b
  let pad := 2^b-survivingDegree d c (subdivisions d c (2^b))
  15+6*(k+pad)+(8+2*(k+pad))*2^b

/-- Both resident directories, including their owner columns, counters and
bounded append rows for the four hidden wires and six local maps per motif. -/
def residentRate (a : ℕ) := 2+20*2^a*ShrinkRankSpace.cap a

/-- Capacity for all live shrinking arenas, chosen from the fixed transition. -/
def levelRate (a b : ℕ) :=
  termRate a 10+selectedRate a+abRate a+survivingRate a b+slotRate a b+residentRate a

variable {k : Type*} [_root_.Field k]

/-- Uniform rate chosen before the input, the number of remaining lanes and the
selected term. It works for separate table arenas and the contiguous output layout. -/
def tableFactor (S : BlockSchedule k) :=
  Finset.univ.sup fun i : Fin S.steps ↦ levelRate (S.degreeExponent i.castSucc)
    (S.degreeExponent i.succ)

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

/-- Per-site scratch allowance for refresh segment columns, demands, term records, supply,
expander tables and output incidence. -/
def refreshRate :=
  let s := RefreshBlockPlan.shape B
  7*s.ports+s.ties+s.stride+3*s.dH+6*s.degree

/-- The resident arrays contain twice the combined number of hidden and
map occurrences, plus one count for each new site in each directory. -/
def residentRate (S : BlockSchedule k) := 20*slotDegree S+2

/-- Reserved field count per table slot, covering the largest shrinking, refresh or resident
workspace with three extra fields. -/
def fieldCount := max (ShrinkLevelSpace.tableFactor S) (max (refreshRate B) (residentRate S))+3

/-- Only the scalar, table, slot and field dimensions are compiled into the
phase programs. The physical directory below uses the resulting catalog
arity and chronological row counts. -/
def geometry : Shape :=
  ⟨0,0,0,0,54,6,slotDegree S,fieldCount B⟩

/-- Expression reading the base address of one of the six tables at the given level. -/
def arena (step : ℕ) (index : Fin 6) : Expr := LevelFields.table (geometry B) step index

/-- Four visits publishing the term base, term stride, layout and absolute operand at header
offsets 36 through 39. -/
def termPointers (step : ℕ) (termHead termStride layout absolute : Expr) : List Visit :=
  let operands : Fin 4 → Expr := ![termHead,termStride,layout,absolute]
  List.ofFn fun j : Fin 4 ↦ BlockPlanner.publish (LevelFields.address step (36+j.val)) (operands j)

/-- The singleton-child placement scan, using consecutive owner, count and child columns of one
word per site. -/
def refreshPlacement (step : ℕ) (table4 : Expr) : Visit :=
  let n := LevelFields.sites step
  ⟨RefreshPlacement.worker,.lit 0,n,![table4,table4.add n,table4.add ((Expr.lit 2).mul n)]⟩

end CompressorRecords.BlockProgram

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTTablePadded
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing padded axis sizes for the routing tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry
open IntegerMultiplication.Staff IntegerMultiplication.Strip

abbrev Descriptor := Tally × Tally

/-- The cap makes unary output polynomial on every input. Density of the
selected box implies that this cap never removes a padded address. -/
def padded (d : Descriptor) : Tally :=
  tally (min (2 ^ d.1.length) (2 * d.2.length))

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_GridProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def siteWidth (b : ℕ) (N : Tally) := tally (b*index b N.length)

def capHint (b : ℕ) (N : Tally) := tally (2^(b+2)*(N.length+1))

def widthWithPorts (k : Tally) := () :: () :: k

def allFields (q : Tally × Tally) :=
  (Iter.lineup (CRTTable.padded q)).map fun i => field (q.1,i)

attribute [local irreducible] rows filledTable allFields capHint siteWidth widthWithPorts

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.NearSquareRoot_InterchangeROMAffineMask
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary arithmetic for affine routing masks

A class specifies the two high carries of a congruence. Its low residue and
the other side's high carry determine a candidate address by ordinary exact
division, both forward and backward. The control program is fixed for all
radices, coefficients, field widths, directions, and carry pairs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAffineMask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
  IntegerMultiplication.Carry

/-- Numerical equality allows non-canonical words. -/
def eqWord (p : Word × Word) := !(lt_ p || lt_ p.swap)

@[fun_prop] theorem negPoly {X : Type} [Codec X] {f : X → Bool} (h : Poly f) :
    Poly (fun x => !(f x)) := h.compose (Easy.finite Bool.not).poly

@[fun_prop] theorem andPoly {X : Type} [Codec X] {f g : X → Bool} (h : Poly f) (j : Poly g) :
    Poly (fun x => f x && g x) := (h.pair j).compose (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly

@[fun_prop] theorem orPoly {X : Type} [Codec X] {f g : X → Bool} (h : Poly f) (j : Poly g) :
    Poly (fun x => f x || g x) := (h.pair j).compose (Easy.finite (fun p : Bool × Bool => p.1 || p.2)).poly

@[fun_prop] theorem eq_poly : Poly eqWord := by
  unfold eqWord Prod.swap
  fun_prop

@[simp] theorem eqWord_true (x y : Word) : eqWord (x,y) = true ↔ value x = value y := by
  simp [eqWord,lt_r]
  omega

end InterchangeAffineMask

end NearSquareRoot
end Computability
end OAI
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

def put (port : ISA.Port r k) (q : Bank × Bits.Word) : Bank :=
  pack fun i => if i=port then q.2 else get i q.1

theorem put_poly (port : ISA.Port r k) : Poly (put port) := by
  apply pack_poly
  intro i
  by_cases h : i=port
  · simpa only [h,ite_true, if_true] using (Easy.snd (X:=Bank) (Y:=Bits.Word)).poly
  · simpa only [h,ite_false, if_false] using (Easy.fst.poly.compose (get_easy i).poly)

def empty (bs : Bits.Word) := bs.isEmpty
theorem empty_poly : Poly empty := by
  convert (Easy.listCase (X:=Bool) true (Easy.const false)).poly using 1
  all_goals try with_reducible_and_instances rfl
  funext xs; cases xs <;> rfl

def tail (bs : Bits.Word) := bs.tail
theorem tail_poly : Poly tail := by
  convert (Easy.listCase (X:=Bool) [] Easy.snd).poly using 1
  all_goals try with_reducible_and_instances rfl
  funext xs; cases xs <;> rfl

attribute [local fun_prop] put_poly empty_poly tail_poly

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Gluing
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing a tape block between consecutive uses in a fixed trace -/

namespace OAI.Computability.MultitapeWeakETH

namespace BlockHistory

variable {I B Q : Type*} (uses : ℕ → I → Prop) [∀ t i, Decidable (uses t i)]

theorem previous_eq_some {t j : ℕ} {i : I} :
    previous uses t i = some j ↔ j < t ∧ uses j i ∧ ∀ u, j < u → u < t → ¬uses u i := by
  induction t with
  | zero => simp [previous]
  | succ t ih =>
    by_cases here : uses t i
    · simp only [previous,ite_eq_left here,Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega,here,fun u l h => by omega⟩
      · rintro ⟨lt,_,last⟩
        by_contra ne
        exact last t (by omega) (by omega) here
    · rw [previous,ite_eq_right here,ih]
      constructor
      · rintro ⟨lt,used,last⟩
        exact ⟨by omega,used,fun u lo hi => by
          by_cases hu : u = t
          · simpa [hu] using here
          · exact last u lo (by omega)⟩
      · rintro ⟨lt,used,last⟩
        have ne : j ≠ t := fun eq => here (eq ▸ used)
        exact ⟨by omega,used,fun u lo hi => last u lo (by omega)⟩

end BlockHistory
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SiteCheck
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Boolean checks at variable slots and clause sites -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open Algorithms.SubexponentialSAT IntegerMultiplication Code Carry FormulaRanks
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (left)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (tail)

/-- Existential search over a materialized list of records. -/
theorem any_poly {A : Type} [Codec A] (test : A → Bool) (ht : Poly test) : Poly (fun xs : List A => xs.any test) := by
  let existsOne (xs : List A) : Bool := List.casesOn (motive:=fun _ => Bool) xs false (fun _ _ => true)
  have p : Poly (fun xs : List A => existsOne (xs.filter test)) :=
    (Poly.filter test ht).compose (Easy.listCase false (Easy.const true)).poly
  convert p using 1
  all_goals try with_reducible_and_instances rfl
  funext xs
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp_all [List.any_cons,List.filter,existsOne]

/-- The third number of a clause endpoint key is its encoded literal.
The one-offset unary representation reverses the parity. -/
def sign (e : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) : Bool := !(half ((tail (tail e)).headD [])).2

variable {n : ℕ} (F : SAT.CNF (Fin n))

def halfAt (bits : End F → Bool) (v : Site F) : (network F).Half v :=
  (fun e _ => bits (.inl e),fun e _ => bits (.inr e))

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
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

/-- Saturating binary-to-unary conversion prevents an invalid memory image
from allocating an unbounded number of cells. -/
def capped (q : Bits.Word × Tally) := tally (min (Bits.value q.1) q.2.length)

end
end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LaneLookup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lane and offset lookup in the packed formula endpoint addresses -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open IntegerMultiplication Code VPVNP Compression NearSquareRoot.Benes PackedSwitches
open TerminalWords NativeGrid

def laneBytes {g : ℕ} (v : BitWord g) : Bits.Word := List.ofFn (fun i => finTwoEquiv (v i))

/-- The column has the two banks of observed endpoint bits. Compute an
offset in unary only up to the length of the supplied bank. -/
def atOffset (q : (Tally × Bits.Word) × Bits.Word) : Bool :=
  Iter.pick false (q.2,capped ((cutLists q.1).2,ruler q.2))

abbrev Observations := Tally × Bits.Word × Bits.Word

/-- The side tag of the end key selects the observed input or output bank. -/
def observed (q : Observations × (Bool × Bits.Word)) : Bool :=
  atOffset ((q.1.1,q.2.2),bif q.2.1 then q.1.2.1 else q.1.2.2)

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SiteRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the endpoint observations of a formula site -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open Algorithms.SubexponentialSAT IntegerMultiplication Code FormulaRanks SyntaxProgram
open VPVNP NearSquareRoot.Benes
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (Context)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (atOwner)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (left)
noncomputable section

abbrev SiteContext := (Tally × Body × Body × Body) × Observations

def row (q : SiteContext × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) : Row :=
  (observed (q.1.2,(left q.2,address (q.1.1,q.2))),sign q.2)

def atSite (q : SiteContext × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) : Bool :=
  let ctx := q.1.1
  let ids := selectWith atOwner ((ctx.2.1,q.2),ctx.2.2.2)
  check (left q.2,ids.map fun e => row (q.1,e))

variable {n g r : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^(g+r)) (wd : SAT.WidthAtMost 3 F)
    (input output : Fin (2^(r+2)) → Bool)

def portBit : End F → Bool :=
  Sum.elim (fun e => input (portOffset F fit wd (.inl e))) (fun e => output (portOffset F fit wd (.inr e)))

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LaneClamp
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checking exactly the unused source bits of a packed formula lane -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open Algorithms.SubexponentialSAT IntegerMultiplication Code FormulaRanks SyntaxProgram
open NearSquareRoot NearSquareRoot.Benes VPVNP Compression PackedSwitches
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (Context)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (left)
noncomputable section

def sourceAddresses (ctx : Context) : List Bits.Word :=
  (ctx.2.2.2.filter left).map fun key => address (ctx,key)

abbrev ClampInput := (Bits.Word × Tally) × List Bits.Word × Bits.Word

/-- The lane prefix and local field width form the address. Each candidate
offset carrying a one must occur in the list of active source addresses. -/
def bad (q : ClampInput × Tally) :=
  let here := q.1.1.1 ++ field (q.1.1.2,q.2)
  Iter.pick false (q.1.2.2,q.2) && !(q.1.2.1.any (fun key => decide (here=key)))

def clamped (q : ClampInput) :=
  !((Iter.lineup (ruler q.2.2)).map (fun j => bad (q,j))).any id

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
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
open scoped Classical
noncomputable section

abbrev LaneQuery := SiteContext × (Bits.Word × Tally)

def siteWord (q : Context × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) :=
  field (q.1.1,countKeys 7 (q.2,q.1.2.2.1))

def tested (q : LaneQuery × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) :=
  let addr := siteWord (q.1.1.1,q.2)
  let lane := (cutLists (q.1.1.2.1,addr)).1
  decide (lane=q.1.2.1) && !(atSite (q.1.1,q.2))

/-- Read the input and output banks of one lane, clamping the unused
input addresses and testing just the sites owned by that lane. -/
def validate (q : LaneQuery) :=
  clamped (q.2,sourceAddresses q.1.1,q.1.2.2.1) && !((q.1.1.2.2.1.map fun key => tested (q,key)).any id)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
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

abbrev Query := Tally × Tally × Word

end OAI.Computability.MultitapeWeakETH.LeafSyntax
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifAdmission
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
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
abbrev Widths := List Tally

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchBanks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Four physical banks in an original switch's half-wire packet -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open IntegerMultiplication Code VPVNP Compression PairSimulation NearSquareRoot.Benes
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (ha : 2 ≤ 2^a)
variable (v : site m g)
variable (h : (state stages a g l).network.Half v)

abbrev FourBanks := (Bits.Word × Bits.Word) × (Bits.Word × Bits.Word)

def splitPacket (q : Tally × Bits.Word) : FourBanks :=
  let (x,rest) := cutLists q
  let (y,rest) := cutLists (q.1,rest)
  let (z,w) := cutLists (q.1,rest)
  ((x,y),(z,w))

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchWord
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape lookup of a switch port and its inverse address -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open IntegerMultiplication Code NearSquareRoot NearSquareRoot.Benes
open CNFNetwork.SiteCheck VPVNP
noncomputable section

abbrev StageKey := SwitchTables × Bool × Tally
abbrev SwitchQuery := StageKey × Bits.Word

def port (q : SwitchQuery) := switchBit (q.1.1,q.1.2.1,q.1.2.2,q.2)

def toggle (q : Tally × Bits.Word) : Bits.Word :=
  let split := cutLists q
  split.1 ++ split.2.modifyHead Bool.not

def move (q : SwitchQuery) : Bits.Word :=
  bif port q then toggle (q.1.2.2,q.2) else q.2

variable {g l : ℕ}
  {t : RawTable}
  {p : Equiv.Perm (_root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l))}
  (side : Bool)
  (j : ℕ)
  (hj : j < g+l)

def key (d : ℕ) (t : RawTable) (side : Bool) (j : ℕ) : StageKey := (generateTables (tally d,t),side,tally j)

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the two observations and the unused outgoing bit at each switch offset -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open IntegerMultiplication Code CNFNetwork CNFNetwork.SyntaxProgram CNFNetwork.SiteCheck
open NearSquareRoot.Benes VPVNP Compression
noncomputable section

abbrev Column := (StageKey × StageKey) × (Tally × Tally × Bits.Word) × FourBanks
abbrev OffsetQuery := Column × Tally

def addressBytes (q : OffsetQuery) := q.1.2.1.2.2 ++ field (q.1.2.1.2.1,q.2)

def chooseBank (q : Bool × Bits.Word × Bits.Word) := bif q.1 then q.2.2 else q.2.1

/-- Outgoing register, discarded outgoing bit, and incoming register. The
incoming offset is evaluated at the predecessor's preimage address. -/
def rowAt (q : OffsetQuery) : Row :=
  let addr := addressBytes q
  let out := port (q.1.1.1,addr)
  let prev := move (q.1.1.2,addr)
  let inc := port (q.1.1.2,prev)
  let banks := q.1.2.2
  (Iter.pick false (chooseBank (out,banks.1),q.2),
   Iter.pick false (chooseBank (!out,banks.1),q.2),
   atOffset ((q.1.2.1.1,prev),chooseBank (inc,banks.2)))

def rows (q : Column) := (Iter.lineup (ruler q.2.2.1.1)).map fun i => rowAt (q,i)

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchFactor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering an original factor's Boolean value from its physical switch rows -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open Algorithms.SubexponentialSAT IntegerMultiplication Code NearSquareRoot NearSquareRoot.Benes
open VPVNP Compression PackedSwitches SyntaxProgram SiteCheck
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (Context)
open scoped Classical
noncomputable section

abbrev Input := Context × Bool × Column
abbrev Columns := Bits.Word × Bits.Word × Bits.Word

def columns (c : Column) : Columns :=
  let rs := PackedSwitches.rows c
  (rs.map Prod.fst,rs.map (fun r => r.2.1),rs.map (fun r => r.2.2))

def inspect (q : Input × Columns) : Bool :=
  let coord := q.1.2.2.2.1
  let c := q.2
  !(c.2.1.any id) && (bif q.1.2.1 then validate ((q.1.1,coord.1,c.1,c.2.2),coord.2.2,coord.2.1)
    else decide (c.1 = c.2.2))

def evaluate (q : Input) := inspect (q,columns q.2.2)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding the stage, side, and lane of an original traversal row -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open IntegerMultiplication Code NearSquareRoot.Benes VPVNP Compression PackedSwitches
open SyntaxProgram SiteCheck
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork (stages)

abbrev StageIndex := Tally × Tally

def tail (s : Tally) : Tally := List.casesOn s [] (fun _ t => t)

def lastIndex (d : Tally) := tail (d++d)

def sideAxis (q : StageIndex) : Bool × Tally :=
  bif Iter.small q.swap then (false,q.2) else (true,(cutLists (q.2,lastIndex q.1)).2)

def prevIndex (q : StageIndex) := bif Iter.small (q.2,[()]) then lastIndex q.1 else tail q.2

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchOrdinal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical preparation of the switch column from its traversal ordinal and packet -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open IntegerMultiplication Code Staff Carry Strip NearSquareRoot.Benes VPVNP Compression PairSimulation
open PackedSwitches SyntaxProgram SiteCheck
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork (stages)
noncomputable section

/-- The quotient picks the base stage. The remainder is reversed to recover the logical lane order. -/
def coordinates (q : Tally × Tally) : Tally × Bits.Word :=
  (tally (q.2.length/2^q.1.length),(field (q.1,tally (q.2.length%2^q.1.length))).reverse)

def quarter (xs : Bits.Word) := (half (half (ruler xs)).1).1

abbrev ColumnArgs := ((Tally × Tally) × SwitchTables) × (Tally × Bits.Word)

def columnAt (q : ColumnArgs) : Bool × Column :=
  let (g,l) := q.1.1
  let d := g++l
  let (i,lane) := coordinates (g,q.2.1)
  let sk (j : Tally) : StageKey := (q.1.2,sideAxis (d,j))
  (Iter.small (i,[()]),((sk i,sk (prevIndex (d,i))),(g,l,lane),splitPacket (quarter q.2.2,q.2.2)))

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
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
open scoped Classical
noncomputable section

abbrev SourceQuery := LeafSyntax.Query × Tally × Bits.Word

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end


