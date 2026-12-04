-- Prove2me | Definitions.hex_ec.hex_0f.Def_OAIQ684E005
-- name    : OAIQ684E005
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:20:43.910046+00:00
-- url     : https://prove2.me/theorems/ec0fd947-8ca9-5aa8-94d1-bc92b7b0b920
-- title:
--   Definitions bundle OAIQ684E005 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 137 declarations of OpenAI's Lean: 68 definitions, 14 inductive types or structures and 55 theorems. The definitions and types are `OAI.Computability.VPVNP.CompressorRecords.Schedule.LevelCalendar.lookedUp`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.LevelCalendar.machine`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.Run.ControlBounds`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.Run.RowStart`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.Run.Step`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.Run.Step.Valid`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.calendarMemory`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.calendarReport`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.launchReport`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.phaseIndex`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.post`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.preparation`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.recipeReport`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.recipeSource`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.rowChoices`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.rowInput`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.rowLog`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.workerRows`, `OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission`, `OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished`, `OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend`, `OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer`, `OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.PlacementWords`, `OAI.Computability.VPVNP.CompressorRecords.SelectedTerms.Batch`, `OAI.Computability.VPVNP.CompressorRecords.SelectedTerms.Grid.d`, `OAI.Computability.VPVNP.CompressorRecords.SelectedTerms.Grid.e`, `OAI.Computability.VPVNP.CompressorRecords.SelectedTerms.batch`, `OAI.Computability.VPVNP.CompressorRecords.SelectedTerms.grid`, `OAI.Computability.VPVNP.CompressorRecords.SelectedTerms.refreshGrid`, `OAI.Computability.VPVNP.CompressorRecords.SelectedTerms.shrinkGrid`, `OAI.Computability.VPVNP.CompressorRecords.TermRecord.headerReports`, `OAI.Computability.VPVNP.CompressorRecords.TermRecord.headers`, `OAI.Computability.VPVNP.CompressorRecords.TermRecord.recordMemory`, `OAI.Computability.VPVNP.CompressorRecords.TermRecord.run`, `OAI.Computability.VPVNP.CompressorRecords.TermRecord.save`, `OAI.Computability.VPVNP.CompressorRecords.TermRecord.saveFlow`, `OAI.Computability.VPVNP.CompressorRecords.TermRecord.saved`, `OAI.Computability.VPVNP.CompressorRecords.TermRecord.withHeaders`, `OAI.Computability.VPVNP.CompressorRecords.TermRecordScan.Fields`, `OAI.Computability.VPVNP.CompressorRecords.TermRecordScan.Inputs` and 42 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `VPVNP_CompressorOnlineBranchCut`, `VPVNP_CompressorOnlineRowInverse`, `VPVNP_CompressorPlacementPersistence`, `VPVNP_CompressorRecordsLevelCalendar`, `VPVNP_CompressorRecordsOnline`, `VPVNP_CompressorRecordsOnlineRun`, `VPVNP_CompressorRecordsRowRecipe`, `VPVNP_CompressorSelectedDirectoryEmission`, `VPVNP_CompressorSelectedDirectoryHistory`, `VPVNP_CompressorSelectedTerms`, `VPVNP_CompressorTermRecord`, `VPVNP_CompressorTermRecordScan`, `VPVNP_CompressorTermWorker`, `VPVNP_CompressorTermWorkerRun`, `VPVNP_CompressorTermWorkerScan`, `VPVNP_LiveOneShot`, `VPVNP_PairSimulationSelectorReindex`, `VPVNP_PairSimulationSelectorRow`, `VPVNP_PairSimulationWorkerCut`, `VPVNP_PairTraversalDirectories`, `VPVNP_PairTraversalLevelDirectories`, `VPVNP_PrimedStackRAMCode`.
--
--   **Imports.** It imports the bundle `OAIQ684E029` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E010`, `OAIQ684E011`, `OAIQ684E012` and `OAIQ684E030`; the statement `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.directory_rows`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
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
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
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
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Definitions.hex_91.hex_20.Def_OAIQ684E029

section
-- module Solutions.OAIQ684.VPVNP_PrimedStackRAMCode
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- Continuation that takes the current register file and external memory and returns an
optional burst report. -/
abbrev Cont (w r : ℕ) := Regs w r → Memory w → Option (Report w)

/-- Execute one straight-line operation, pass the resulting registers and memory to the
continuation, and prepend its event to a successful report. -/
def Op.run (pub : Fin k → Word w) (state : Word w) (op : Op r k) (next : Cont w r) :
    Cont w r := fun regs mem ↦ (op.effect pub state regs mem).bind fun (e, rs, m) =>
      (next rs m).map (Report.prepend e)

/-- Execute the straight-line block in list order before invoking the continuation with its
final registers and memory. -/
def run (ops : List (Op r k)) (pub : Fin k → Word w) (state : Word w) (next : Cont w r) :
    Cont w r := ops.foldr (Op.run pub state) next

/-- Evaluate a whole block, retaining the post-state for a subsequent block. -/
def trace (pub : Fin k → Word w) (state : Word w) :
    List (Op r k) → Regs w r → Memory w → Option (List (Event w) × Regs w r × Memory w)
  | [], rs, m => some ([], rs, m)
  | op :: rest, rs, m => do
    let (e, rs, m) ← op.effect pub state rs m
    let (es, rs, m) ← trace pub state rest rs m
    return (e :: es, rs, m)

theorem run_eq_trace (ops : List (Op r k)) (pub : Fin k → Word w) (state : Word w)
    (next : Cont w r) (regs : Regs w r) (mem : Memory w) :
    run ops pub state next regs mem =
      (trace pub state ops regs mem).bind fun (es, rs, m) =>
        (next rs m).map fun t => ⟨es ++ t.events, t.result⟩ := by
  induction ops generalizing regs mem with
  | nil => simp [run, trace]
  | cons op ops ih =>
    change op.run pub state (run ops pub state next) regs mem = _
    cases he : op.effect pub state regs mem with
    | none => simp [Op.run, trace, he]
    | some a =>
      obtain ⟨e, rs, m⟩ := a
      cases ht : trace pub state ops rs m with
      | none => simp [Op.run, trace, he, ih rs m, ht]
      | some a =>
        obtain ⟨es, rs', m'⟩ := a
        cases hn : next rs' m' <;> simp [Op.run, trace, he, ih rs m, ht, hn, Report.prepend]

/-- Concatenation runs the two blocks with the actual intermediate registers and memory. -/
theorem trace_append (pub : Fin k → Word w) (state : Word w) (a b : List (Op r k))
    (regs : Regs w r) (mem : Memory w) :
    trace pub state (a ++ b) regs mem =
      (trace pub state a regs mem).bind fun (es, rs, m) =>
        (trace pub state b rs m).map fun (fs, rs', m') => (es ++ fs, rs', m') := by
  induction a generalizing regs mem with
  | nil => simp [trace]
  | cons op a ih =>
    cases he : op.effect pub state regs mem with
    | none => simp [trace, he]
    | some t =>
      obtain ⟨e, rs, m⟩ := t
      cases ht : trace pub state a rs m with
      | none => simp [trace, he, ih, ht]
      | some t =>
        obtain ⟨es, rs', m'⟩ := t
        cases hf : trace pub state b rs' m' <;> simp [trace, he, ih, ht, hf]

theorem execute_reject (M : Machine w p r k) (c : Config w p r) (mem : Memory w)
    (bits : List Bool) (f : ℕ) (hb : M.code c.pc = .reject) :
    execute M.program f c mem bits = none := by
  cases f <;> simp [execute, Machine.program, hb, Instr.run]

theorem program_step (M : Machine w p r k) (c : Config w p r) :
    M.program.step c = (M.code c.pc).run M.publicData c := rfl

/-- Native execution consumes one instruction of fuel per line and agrees
with the block semantics on registers, external memory and every event. -/
theorem Contains.execute {M : Machine w p r k} {bad start stop : Fin p} {ops : List (Op r k)}
    (h : Contains M bad start ops stop) (hb : M.code bad = .reject)
    (state : Word w) (regs : Regs w r) (priv : Word w → Word w)
    (mem : Memory w) (bits : List Bool) (f : ℕ) :
    BurstRAM.execute M.program (f + ops.length) ⟨start, state, regs, priv⟩ mem bits =
      run ops M.publicData state
        (fun regs mem ↦ BurstRAM.execute M.program f ⟨stop, state, regs, priv⟩ mem bits) regs mem := by
  induction h generalizing regs mem with
  | nil => rfl
  | @cons pc next stop op ops hhead htail ih =>
    have hre : BurstRAM.execute M.program (f + ops.length) ⟨bad, state, regs, priv⟩ mem bits = none :=
      execute_reject _ _ _ _ _ hb
    cases op <;>
      simp only [List.length_cons, BurstRAM.execute, program_step, hhead,
        Op.emit, Instr.resize, Instr.run, Config.put, run, List.foldr_cons, Op.run, Op.effect, Option.bind_some]
    all_goals first | exact congrArg (fun z => Option.map _ z) (ih _ _) | split <;> simp_all [run]

end PrimedStackRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- Instantiate the level calendar's instruction table at the chosen word width and five public
operands. -/
abbrev machine (A : Calendar d) (pub : Fin 5 → Word w) := (table A).instantiate w pub

theorem code_head (A : Calendar d) (pub : Fin 5 → Word w) (i : Fin 31) :
    (machine A pub).code (head A i) = (headCode A i).resize w := by
  simp [machine, table, Template.instantiate, head]
theorem code_slot (A : Calendar d) (pub : Fin 5 → Word w) (i : Fin A.size) (q : Fin 3) :
    (machine A pub).code (slot A i q) = (slotCode A i q).resize w := by
  simp [machine, table, Template.instantiate, slot]

theorem lit_val (A : Calendar d) (n : ℕ) (hn : n < A.size+d+A.rowPitch+A.levelsPerBlock+2) :
    (lit A n).val = n := Nat.mod_eq_of_lt (hn.trans_le (Nat.le_pow_clog (by decide) _))

theorem step (A : Calendar d) (pub : Fin 5 → Word w) (pc : Fin (PCs A)) (s : Word w)
    (rs : Fin 11 → Word w) (priv : Word w → Word w) :
    (machine A pub).program.step ⟨pc,s,rs,priv⟩ = ((machine A pub).code pc).run pub ⟨pc,s,rs,priv⟩ := rfl

def lookedUp (A : Calendar d) (i : Fin A.size) (rs : Fin 11 → Word w) (n : ℕ) : Report w :=
  ⟨List.replicate (2*n+3) .tick ++ [.write (rs 7) (LiveStageLink.tagWord w (A.planner i).succ)],some (rs 8)⟩

theorem scan (A : Calendar d) (pub : Fin 5 → Word w) (s : Word w)
    (m : Memory w) (bs : List Bool) (f : ℕ) (i : Fin A.size) (room : A.size ≤ 2^w)
    (rs : Fin 11 → Word w) (hr : rs 4 = (i.val : Word w)) (k n : ℕ) (hn : k+n = i.val) :
    execute (machine A pub).program (f+5+2*n) ⟨lookup A k,s,rs,fun _ ↦ 0⟩ m bs =
      if bs = [] then some (lookedUp A i rs n) else none := by
  induction n generalizing k rs with
  | zero =>
    have hk : k = i.val := by omega
    subst k
    rw [show lookup A i.val = slot A i 0 by simp [lookup,i.isLt]]
    have hidx := lit_val A i.val (by have := i.isLt; omega)
    have htag := lit_val A ((A.planner i).val+1) (by have := (A.planner i).isLt; omega)
    by_cases hb : bs = [] <;>
      simp (config := {decide := true}) [execute, step, code_slot, slotCode, code_head, headCode,
        Instr.resize, Instr.run, Config.put, hidx, htag, hr, hb, lookedUp,
        LiveStageLink.tagWord, Report.prepend]
  | succ n ih =>
    have hk : k < i.val := by omega
    let j : Fin A.size := ⟨k,hk.trans i.isLt⟩
    have he : lookup A k = slot A j 0 := by simp [lookup,j,j.isLt]
    have hne : (i.val : Word w) ≠ (k : Word w) := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (hk.trans_le (i.isLt.trans_le room).le),
        Nat.mod_eq_of_lt (i.isLt.trans_le room)] at hv
      omega
    have hidx := lit_val A j.val (by have := j.isLt; omega)
    let rs' := Function.update rs (10 : Fin 11) (k : Word w)
    have hrest := ih rs' (by simpa [rs'] using hr) (k+1) (by omega)
    rw [show f+5+2*(n+1) = (f+5+2*n)+2 by omega, he]
    simp (config := {decide := true}) only [execute, step, code_slot, slotCode, Instr.resize,
      Instr.run, Config.put, hidx, Fin.ofNat_eq_cast, Function.update_self, Function.update_of_ne (show (4:Fin 11) ≠ 10 by decide),
      hr, hne, ↓reduceIte, j]
    rw [hrest]
    by_cases hb : bs = [] <;> simp (config := {decide := true}) [hb,lookedUp,rs',
      Report.prepend, show 2*(n+1)+3 = (2*n+3)+2 by omega, List.replicate_succ]

set_option maxRecDepth 8192 in
theorem finish (A : Calendar d) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (bs : List Bool) (f : ℕ) (i : Fin A.size) (room : A.size ≤ 2^w)
    (rs : Fin 11 → Word w) (hr : rs 4 = (i.val : Word w)) :
    execute (machine A pub).program ((f+5+2*i.val)+13) ⟨head A 14,s,rs,fun _ ↦ 0⟩ m bs =
      if bs = [] then some (finishing A pub i rs m) else none := by
  have hp := lit_val A A.levelsPerBlock (by omega)
  have hrow := lit_val A A.rowPitch (by omega)
  have hone := lit_val A 1 (by omega)
  simp (config := {decide := true}) [execute, step, code_head, headCode, Instr.resize, Instr.run,
    Config.put, hp, hrow, hone, BinaryOp.eval]
  rw [scan A pub s m bs f i room _ (by simpa using hr) 0 i.val (by omega)]
  by_cases hb : bs = [] <;> simp (config := {decide := true}) [hb,finishing,lookedUp,
    Report.prepend, Function.comp_def, List.replicate_succ]

theorem atStart (A : Calendar d) (pub : Fin 5 → Word w) (s : Word w) :
    (machine A pub).program.start s = ⟨head A 0,s,fun _ ↦ 0,fun _ ↦ 0⟩ := rfl

set_option maxRecDepth 8192 in
/-- The ordinal selects a planner from the finite program text. The bound, ordinal and level-stride
reads are followed by the planner tag write. The return word points
to the current header for the planner to read on the next call. -/
theorem execute_dispatch (A : Calendar d) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (bs : List Bool) (active : m (pub 2).val < m (pub 3).val)
    (i : Fin A.size) (hi : A.phase (m (pub 2).val).val = i.val)
    (room : A.size < 2^w) {cap : ℕ} (hc : 30+2*A.size ≤ cap) :
    execute (machine A pub).program cap ((machine A pub).program.start s) m bs =
      if bs = [] then some (dispatchReport A pub m i) else none := by
  let ord := m (pub 2).val
  change A.phase ord.val = i.val at hi
  have hord : (ord.val : Word w) = ord := Fin.ext (Nat.mod_eq_of_lt ord.isLt)
  have hpre : A.initial.length < 2^w := by unfold Calendar.size at room; omega
  have hblock : A.block.length < 2^w := by unfold Calendar.size at room; omega
  have hp := lit_val A A.initial.length (by unfold Calendar.size; omega)
  have hb := lit_val A A.block.length (by unfold Calendar.size; omega)
  have hz := lit_val A 0 (by omega)
  have hcmp : ord < (A.initial.length : Word w) ↔ ord.val < A.initial.length := by
    change ord.val < A.initial.length % (2^w) ↔ _
    rw [Nat.mod_eq_of_lt hpre]
  rw [atStart]
  by_cases init : ord.val < A.initial.length
  · have hc' : 27+2*i.val ≤ cap := by have := i.isLt; omega
    obtain ⟨f,hf⟩ : ∃ f, cap = ((f+5+2*i.val)+13)+9 := ⟨cap-(27+2*i.val),by omega⟩
    have hw := hcmp.mpr init
    have hidx : ord = (i.val : Word w) := by
      have hx : ord.val = i.val := by simpa only [Calendar.phase, init, ↓reduceIte] using hi
      exact hord.symm.trans (congrArg (fun n : ℕ ↦ (n : Word w)) hx)
    rw [hf]
    generalize hfuel : (f+5+2*i.val)+13 = rest
    simp (config := {decide := true}) [execute, step, code_head, headCode, Instr.resize, Instr.run,
      Config.put, hp, hz, active, show m (pub 2).val < (A.initial.length : Word w) from hw]
    rw [← hfuel, finish A pub s m bs f i room.le _ (by simpa using hidx)]
    by_cases hs : bs = [] <;> simp (config := {decide := true}) [hs,dispatchReport,boot,finishing,
      header, Report.prepend, Function.comp_def, List.replicate_succ, Calendar.level,
      show (m (pub 2).val).val < A.initial.length from init]
  · have hc' : 30+2*i.val ≤ cap := by have := i.isLt; omega
    obtain ⟨f,hf⟩ : ∃ f, cap = ((f+5+2*i.val)+13)+12 := ⟨cap-(30+2*i.val),by omega⟩
    have hw := mt hcmp.mp init
    have hsub : (ord-(A.initial.length : Word w)).val = ord.val-A.initial.length := by
      have hx : ord - (A.initial.length : Word w) = ((ord.val-A.initial.length : ℕ) : Word w) := by
        rw [Nat.cast_sub (Nat.le_of_not_gt init), hord]
      rw [hx, Fin.val_natCast, Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt ord.isLt)]
    have hidx : (A.initial.length : Word w) + ((ord.val-A.initial.length)%A.block.length : ℕ) =
        (i.val : Word w) := by
      rw [← Nat.cast_add]
      exact congrArg (fun n : ℕ ↦ (n : Word w)) (by simpa only [Calendar.phase, init, ↓reduceIte] using hi)
    rw [hf]
    generalize hfuel : (f+5+2*i.val)+13 = rest
    simp (config := {decide := true}) [execute, step, code_head, headCode, Instr.resize, Instr.run,
      Config.put, hp, hb, active, show ¬m (pub 2).val < (A.initial.length : Word w) from hw, BinaryOp.eval]
    rw [← hfuel, finish A pub s m bs f i room.le _ (by
      simpa (config := {decide := true}) [show (m (pub 2).val-(A.initial.length : Word w)).val =
        (m (pub 2).val).val-A.initial.length from hsub, Nat.mod_eq_of_lt hblock] using hidx)]
    by_cases hs : bs = [] <;> simp (config := {decide := true}) [hs,dispatchReport,boot,finishing,
      header, Report.prepend, Function.comp_def, List.replicate_succ, Calendar.level,
      show ¬(m (pub 2).val).val < A.initial.length from init, show (m (pub 2).val-(A.initial.length : Word w)).val =
        (m (pub 2).val).val-A.initial.length from hsub, Nat.mod_eq_of_lt hblock]

/-- The selected recipe sees the original ordinal and directory. There are
three reads, one tag write, and zero nondeterministic choices. -/
theorem dispatch_effect (A : Calendar d) (pub : Fin 5 → Word w) (m : Memory w) (i : Fin A.size) :
    let rep := dispatchReport A pub m i
    after m rep.events = writeMemory m (pub 4) (LiveStageLink.tagWord w (A.planner i).succ) ∧
    rep.result = some (header A pub m) ∧ rep.probes = 4 ∧ choiceBits rep.events = [] := by
  let n := 2*i.val+3+5
  let v := LiveStageLink.tagWord w (A.planner i).succ
  have ho := ticks_write n (pub 4) v
  dsimp only
  by_cases h : (m (pub 2).val).val < A.initial.length <;>
    simp (config := {decide := true}) only [dispatchReport, h, ↓reduceIte, boot, List.cons_append,
      List.nil_append, List.append_assoc, List.replicate_succ, after, List.foldl_append, List.foldl_cons,
      update, List.foldl_nil, Report.probes, countProbes, choiceBits, true_and]
  all_goals change writeMemory (after m (List.replicate n .tick)) (pub 4) v = _ ∧
    1+(1+(1+countProbes (List.replicate n .tick ++ [.write (pub 4) v]))) = _ ∧
    choiceBits (List.replicate n .tick ++ [.write (pub 4) v]) = []
  all_goals rw [(ticks m n).1,ho.1,ho.2]; exact ⟨rfl,rfl,rfl⟩

end CompressorRecords.Schedule.LevelCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveOneShot
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing a single-call stage of the live program

The descriptor initializer ends by returning a word. At its stage boundary
this is a normal accepting exit that lets the linker select the next stage.
The instruction trace, bit consumption, memory probes, and required fuel
agree with the original call.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveOneShot

open BurstRAM BurstRAM.PrivateRAM

variable {p r k w : ℕ}

def closeAction {C : Type*} : CallAction w C → CallAction w C
  | .finish _ => .finish none
  | action => action

end LiveOneShot

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRowRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem assign_effect (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (rs : Regs w r) (aux : Fin 2 → Word w) (a : Assign r k) :
    a.code.effect pub s (Fin.append rs aux) m = some (a.rhs.event m rs,
      Fin.append (Function.update rs a.dst (a.rhs.value pub s m rs)) aux, m) := by
  obtain ⟨i,x⟩ := a
  cases x <;> simp [Assign.code, RHS.value, RHS.event, Op.effect, low, update_left]

end CompressorRecords.RowRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem phase_count : (calendar plan).size = q₀ := by
  simp [calendar, LevelCalendar.recipeCalendar, LevelCalendar.Calendar.size]

/-- Identify a recipe's configuration index with its slot in the constructed planner calendar. -/
def phaseIndex (j : Fin q₀) : Fin (calendar plan).size := Fin.cast (phase_count plan).symm j

theorem phase_tag (j : Fin q₀) :
    LiveStageLink.tagWord w ((calendar plan).planner (phaseIndex plan j)).succ =
      LiveStageLink.tagWord w (recipeIndex d j) := by
  apply congrArg (Fin.ofNat (2^w))
  apply (LevelCalendar.recipe_tag d initial phases (arity C+3) plan.levelsPerBlock (phaseIndex plan j)).trans
  simp [phaseIndex,recipeIndex]
  omega

/-- One real calendar call selects the next row recipe in the shared tag
cell and returns the header pointer to it. -/
theorem calendar_call (ports : Ports w) (state : Word w) (m : Memory w) (j : Fin q₀)
    (htag : m ports.tag.val = LiveStageLink.tagWord w (calendarIndex d q₀)) (fits : D₀ ≤ 2^w)
    (active : m ports.ordinal.val < m ports.rows.val)
    (hj : (calendar plan).phase (m ports.ordinal.val).val = j.val)
    {cap : ℕ} (hcap : 30+2*q₀+2*D₀+5 ≤ cap) :
    execute (program plan ports) cap ((program plan ports).start state) m [] =
      some (linked ports (calendarIndex d q₀)
        (LevelCalendar.dispatchReport (calendar plan) ports.data m (phaseIndex plan j))) := by
  apply call plan ports _ state m [] htag fits hcap
  simp only [slots, calendarIndex, Fin.addCases_right, Fin.cons_zero]
  apply LevelCalendar.execute_dispatch (calendar plan) ports.data state m [] active (phaseIndex plan j) hj
  · rw [phase_count]; unfold N at fits; omega
  · rw [phase_count]

/-- The accepting source report of a row recipe, using the write events computed from the block
header state and entry memory. -/
def recipeSource (ports : Ports w) (j : Fin q₀) (state : Word w) (m : Memory w) : Report w :=
  ⟨((plan.recipes j).2.report ports.data state m).events,none⟩

/-- Stage zero loads the currently addressed row and installs its worker's
parameter frame. -/
theorem launch_call (ports : Ports w) (state : Word w) (m : Memory w)
    (htag : m ports.tag.val = 0) (fits : D₀ ≤ 2^w)
    (active : m ports.ordinal.val < m ports.rows.val) {cap : ℕ}
    (hcap : 20+6*(arity C+1)+2*D₀+5 ≤ cap) :
    execute (program plan ports) cap ((program plan ports).start state) m [] =
      some (linked ports (launchIndex d q₀) (Controller.rowReport (arity C) ports.data m)) := by
  apply call plan ports (launchIndex d q₀) state m [] htag fits hcap
  simp only [slots,launchIndex,Fin.addCases_left,Fin.cons_zero]
  exact Controller.execute_row (arity C) ports.data state m [] _ active le_rfl

/-- The linked calendar report dispatching the recipe for the specified phase. -/
def calendarReport (ports : Ports w) (m : Memory w) (j : Fin q₀) :=
  linked ports (calendarIndex d q₀) (LevelCalendar.dispatchReport (calendar plan) ports.data m (phaseIndex plan j))

/-- The linked report of a recipe that writes its row and hands control to the launcher. -/
def recipeReport (ports : Ports w) (j : Fin q₀) (state : Word w) (m : Memory w) :=
  linked ports (recipeIndex d j) (recipeSource plan ports j state m)

/-- The linked controller report that installs the newly prepared row and dispatches its data
worker. -/
def launchReport (C : Catalog d) (q : ℕ) (ports : Ports w) (m : Memory w) :=
  LiveStageLink.linkedReport (handoff d q) ports.tag (launchIndex d q) (Controller.rowReport (arity C) ports.data m)

theorem calendar_effect (ports : Ports w) (m : Memory w) (j : Fin q₀) :
    let out := calendarReport plan ports m j
    out.result = some (LevelCalendar.header (calendar plan) ports.data m) ∧
      after m out.events = writeMemory m ports.tag (LiveStageLink.tagWord w (recipeIndex d j)) ∧
      out.probes = 5 ∧ choiceBits out.events = [] := by
  obtain ⟨hm,hr,hp,hb⟩ := LevelCalendar.dispatch_effect (calendar plan) ports.data m (phaseIndex plan j)
  obtain ⟨hs,he,hc,hk⟩ := returned ports (calendarIndex d q₀) m _ hr
  rw [phase_tag plan] at hm
  exact ⟨hs,he.trans hm,hc.trans (by rw [hp]),hk.trans hb⟩

theorem launch_effect (ports : Ports w) (m : Memory w) :
    let out := launchReport C q₀ ports m
    out.result = some (Directory.start C ports m) ∧ after m out.events = Directory.prepared C ports m ∧
      out.probes = 7+2*(arity C+1) ∧ choiceBits out.events = [] := by
  obtain ⟨hr,hm,hp,hb⟩ := returned ports (launchIndex d q₀) m (Controller.rowReport (arity C) ports.data m) rfl
  obtain ⟨_,hc,hk⟩ := Controller.rowReport_cost (arity C) ports.data m
  exact ⟨hr,hm,hp.trans (by change countProbes _+1 = _; rw [hc]; omega),hb.trans hk⟩

/-- Wrap the worker reports in execution order, advancing the source memory after each call so
the next frame is read from its actual entry memory. -/
def workerRows (C : Catalog d) (q : ℕ) (ports : Ports w) (i : Fin d) :
    Memory w → List (Report w) → List (Report w)
  | _, [] => []
  | m, rep :: rs => activeReport C q ports i m rep :: workerRows C q ports i (after m rep.events) rs

/-- Memory after calendar dispatch has written the selected recipe's stage tag. -/
def calendarMemory (ports : Ports w) (m : Memory w) (j : Fin q₀) :=
  writeMemory m ports.tag (LiveStageLink.tagWord w (recipeIndex d j))

/-- Memory after the selected recipe writes its row at the computed address and sets the
launcher tag. -/
def rowInput (ports : Ports w) (m : Memory w) (j : Fin q₀) : Memory w :=
  let pre := calendarMemory (d := d) ports m j
  let s := LevelCalendar.header (calendar plan) ports.data m
  let R := (plan.recipes j).2
  writeMemory (Greedy.writeRow pre (R.address ports.data s pre) (R.words ports.data s pre)) ports.tag 0

/-- The calendar dispatch, recipe execution and worker launch reports that precede the data
calls of one online row. -/
def preparation (ports : Ports w) (m : Memory w) (j : Fin q₀) : List (Report w) :=
  [calendarReport plan ports m j,
   recipeReport plan ports j (LevelCalendar.header (calendar plan) ports.data m) (calendarMemory (d := d) ports m j),
   launchReport C q₀ ports (rowInput plan ports m j)]

/-- All reports for one online row, including preparation, the ordered data calls and the
closing return to the calendar. -/
def rowLog (ports : Ports w) (m : Memory w) (j : Fin q₀) (row : Directory.Row d w) :=
  preparation plan ports m j ++ workerRows C q₀ ports row.worker (row.dataMemory C ports) row.reports ++
    [stopReport C q₀ ports row.worker (row.endMemory C ports)]

/-- The row's final worker memory with the stage tag set to resume the calendar. -/
def post (C : Catalog d) (q : ℕ) (ports : Ports w) (row : Directory.Row d w) :=
  writeMemory (row.endMemory C ports) ports.tag (LiveStageLink.tagWord w (calendarIndex d q))

/-- The complete choice-stream list for the row, with empty streams for its three preparation
calls and its closing call. -/
def rowChoices (row : Directory.Row d w) := [] :: [] :: [] :: (row.choices ++ [[]])

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnlineRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "D₀" => N d q₀

/-- The recipe and data worker on this actual path. -/
structure Step (d q w : ℕ) where
  /-- Index of the row recipe chosen by the calendar at this step's ordinal. -/
  phase : Fin q
  /-- The selected worker's directory row, including its entry memory, fuel, branch streams and
  source reports. -/
  row : Directory.Row d w

/-- Each phase starts from actual RAM and has enough private fuel to
evaluate its recipe and to execute each source call. -/
structure Step.Valid (cap : ℕ) (m : Memory w) (step : Step d q₀ w) : Prop where
  phase : (calendar plan).phase (m ports.ordinal.val).val = step.phase.val
  active : m ports.ordinal.val < m ports.rows.val
  input : step.row.input = rowInput plan ports m step.phase
  source : step.row.Valid C ports
  recipeCap : (plan.recipes step.phase).2.code.length+1+2*D₀+5 ≤ cap
  dataCap : step.row.fuel+3+4*((C step.row.worker).params+1)+2*D₀+5 ≤ cap

end CompressorRecords.Schedule.Online.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineRowInverse
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering a physical descriptor row on an accepting run

The calendar, recipe, launcher, data worker and closing call are inverted on
the same choice stream. Only the worker uses private choice bits. Its local
invariant supplies the valid frame, live cursor, and private clock for every
successful call, including calls reached by arbitrary submitted tapes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online.Run

open BurstRAM

variable {d initial phases w : ℕ} {C : Catalog d} (plan : Config C initial phases) (ports : Ports w)
local notation "q₀" => initial+phases
local notation "D₀" => N d q₀

/-- All data needed to enter a source row in the current physical memory.
The invariant and its advancement rule concern one data call at a time. -/
structure RowStart (cap : ℕ) (m : Memory w) where
  /-- Calendar phase selected for the current row ordinal at entry to the inverse run. -/
  phase : Fin q₀
  /-- Catalog index of the data worker launched for this row. -/
  worker : Fin d
  /-- Private fuel bound available to each data-worker call while recovering the row. -/
  fuel : ℕ
  /-- Predicate on the worker cursor and memory used to validate successive calls within the
  row. -/
  invariant : Word w → Memory w → Prop
  calendarPhase : (calendar plan).phase (m ports.ordinal.val).val = phase.val
  liveRow : rowInput plan ports m phase ports.ordinal.val < rowInput plan ports m phase ports.rows.val
  positiveFuel : 0 < fuel
  recipeCap : (plan.recipes phase).2.code.length+1+2*D₀+5 ≤ cap
  dataCap : fuel+3+4*((C worker).params+1)+2*D₀+5 ≤ cap
  ready : let entry := rowInput plan ports m phase
    Ready C worker ports (Directory.words C ports worker entry) (Directory.bound C ports entry)
      (Directory.prepared C ports entry)
  initialInv : let entry := rowInput plan ports m phase
    invariant (Directory.start C ports entry) (Directory.prepared C ports entry)
  dataStep : let entry := rowInput plan ports m phase
    WorkerStep ports worker (Directory.words C ports worker entry) (Directory.bound C ports entry) cap fuel invariant

end CompressorRecords.Schedule.Online.Run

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
local notation "D" => N d q

/-- All non-data instruction bounds are fixed by the finite program. -/
structure ControlBounds (_plan : Config C initial phases) (cap : ℕ) : Prop where
  tags : D ≤ 2^w
  calendar : 30+2*q+2*D+5 ≤ cap
  launch : 20+6*(arity C+1)+2*D+5 ≤ cap

end CompressorRecords.Schedule.Online.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalDirectories
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Connecting the placement directories to the native traversal table

The native Appendix E scan records each old identifier under its placed new
site. Those directories, a common zero count for the leaves, and the end of
the raw arena supply all inputs to the traversal-table writer. The source
records retain the physical numbering of the chosen compression branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open BurstRAM CompressorRecords LocalHistory NetworkKernel Compression
open scoped Fin.CommRing

variable {w : ℕ} {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}
variable {N Y : Network}

/-- A completed numerical placement pass with its concrete raw memory regions.
The native owner map is the term's actual placement in the two site orders. -/
structure Directory {N : Network} (t : Term A N) (old : Order N.Site) (next : Order t.output.Site)
    (mem : Memory w) (limit : ℕ) where
  /-- Six public directory words locating the old-site, output-site, count, and preimage row
  data for a selected pass. -/
  pub : Fin 6 → Word w
  oldCount : (pub 0).val = old.length
  newCount : (pub 2).val = next.length
  regions : RowRegions pub
  inputEnd : (pub 5).val + (pub 2).val * (pub 4).val ≤ limit
  collected : PreimagesAt pub (encodedPlacement old.entries.symm next.entries.symm t.place)
    mem old.length
  capacity : ∀ v : Word w, v < pub 2 →
    (preimagePrefix (encodedPlacement old.entries.symm next.entries.symm t.place) v
      old.length).length ≤ (pub 4).val

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalLevelDirectories
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring physical preimage directories to the selected term chain

The shrink and refresh scanners retain their level number in the public table
layout. A directory for each selected level therefore gives the directories
of the selected chain, with the same physical old- and new-site numbering.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open CompressorRecords NetworkKernel LocalHistory Compression BurstRAM

variable {w : ℕ} {k A : Type*} [Field k] [CommRing A] {S : BlockSchedule k}
variable {B : S.Templates} {f : B.Entry → A} {hf : B.IsSolution f}

/-- The completed placement scan attached to one concrete compressor level. -/
abbrev LevelDirectory (v : SelectedLevel B f hf) (raw : Memory w) (limit : ℕ) :=
  Directory (v.pass.step.term v.term) (siteOrder v.input)
    ((v.pass.output_eq v.term).symm ▸ siteOrder (v.pass.next v.term)) raw limit

open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPlacementPersistence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining a completed placement directory through later stages

The traversal only reads the owner column, count column and bounded child
rows of each elementary placement. Preserving those three regions carries
the typed directory from the producing memory to the final descriptor
memory, even as later workers update the scheduler and other levels.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows.Directory

open BurstRAM CompressorRecords LocalHistory NetworkKernel Compression
open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)
open scoped Classical

variable {w : ℕ} {A : Type*} [CommRing A] {N : Network} {t : Term A N}
variable {old : Order N.Site} {next : Order t.output.Site} {m m' : Memory w} {limit : ℕ}

/-- The bounded physical data cells of the raw placement, including
the unused capacity in every child row. -/
def cells (pub : Fin 6 → Word w) (x : ℕ) : Prop :=
  ((pub 1).val ≤ x ∧ x < (pub 1).val+(pub 0).val) ∨
  ((pub 3).val ≤ x ∧ x < (pub 3).val+(pub 2).val) ∨
  ((pub 5).val ≤ x ∧ x < (pub 5).val+(pub 2).val*(pub 4).val)

omit [CommRing A] in
theorem cells_interval (d : Directory t old next m limit) {x : ℕ} (h : cells d.pub x) :
    (d.pub 1).val ≤ x ∧ x < limit := by
  obtain ⟨hc,hr,_⟩ := d.regions
  have hlim := d.inputEnd
  rcases h with h|h|h <;> omega

/-- A later worker can change any address outside the actual placement
arrays. The same table, bounds and ordered preimage witnesses then apply
in the later memory. -/
def transport (d : Directory t old next m limit) (agree : SourceTransport.Agree (cells d.pub) m m') :
    Directory t old next m' limit := by
  refine ⟨d.pub,d.oldCount,d.newCount,d.regions,d.inputEnd,⟨?_,?_⟩,d.capacity⟩
  · intro i hi
    change m' (d.pub 1+i).val = _
    have hlo := d.regions.ownersBeforeCounts
    have hv : i.val < (d.pub 0).val := hi
    have haddr : (d.pub 1+i).val = (d.pub 1).val+i.val :=
      (Fin.val_add ..).trans (Nat.mod_eq_of_lt (by have h' := (d.pub 3).isLt; omega))
    have region : cells d.pub (d.pub 1+i).val := Or.inl (by rw [haddr]; omega)
    exact (agree _ region).symm.trans (d.collected.owners i hi)
  · intro v hv
    obtain ⟨hc,hr⟩ := d.collected.rows v hv
    have count := countAt_val d.regions hv
    have row := rowAt_val d.regions hv
    have vmax : v.val < (d.pub 2).val := hv
    have cap := d.capacity v hv
    refine ⟨(congrArg Fin.val (agree _ (Or.inr (Or.inl (by rw [count]; omega))))).symm.trans hc,?_⟩
    intro i
    have hi := i.isLt.trans_le cap
    have hg := Nat.mul_le_mul_right (d.pub 4).val (Nat.succ_le_of_lt vmax)
    rw [Nat.succ_mul] at hg
    have region : cells d.pub ((rowAt d.pub v).val+i.val) := Or.inr (Or.inr (by rw [row]; omega))
    exact (agree _ region).symm.trans (hr i)

end PairSimulation.TraversalRows.Directory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermRecord
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.bitField_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.pair_length _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing a motif term descriptor in external memory

A local demand record supplies the widths. A sequence of fixed native calls
writes the selected rounded-grid row and repetition count, followed by one
word per admitted supply coordinate. Every transition carries just the
previous return word and the post-call memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermRecord

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM
open MotifGrid MotifBlocks MotifConversion MotifSelector
open scoped Fin.CommRing

variable {w : ℕ}

/-- A returned row number or repetition word is stored in its descriptor cell.
The second public word is the cursor passed to the next native call. -/
def saveFlow : Flow 3 2 :=
  .seq (.line (.stateWord 0)) <|
  .seq (.line (.publicWord 1 0)) <|
  .seq (.line (.write 1 0)) (.line (.publicWord 2 1))

/-- Run the native store that saves the incoming value at `target` and returns `next` for the
following call. -/
def save (target next value : BurstRAM.Word w) (mem : Memory w) : Option (Report w) :=
  let prog := (saveFlow.template (some 2)).instantiate w ![target,next]
  execute prog.program 5 (prog.program.start value) mem []

/-- Exact four-event report of the single-cell save, including the return word for the next
call. -/
def saved (target next value : BurstRAM.Word w) : Report w :=
  ⟨[.tick,.tick,.write target value,.tick],some next⟩

theorem save_native (target next value : BurstRAM.Word w) (mem : Memory w) :
    save target next value mem = some (saved target next value) ∧
      after mem (saved target next value).events = writeMemory mem target value := by
  let pub : Fin 2 → BurstRAM.Word w := ![target,next]
  let rs : Regs w 3 := fun _ => 0
  let a := Function.update rs 0 value
  let b := Function.update a 1 target
  let out := Function.update b 2 next
  let mem' := writeMemory mem target value
  have ha : Flow.Exec pub value (.line (.stateWord 0)) rs mem [.tick] a mem := .line rfl
  have hb : Flow.Exec pub value (.line (.publicWord 1 0)) a mem [.tick] b mem := .line rfl
  have hc : Flow.Exec pub value (.line (.write 1 0)) b mem [.write target value] b mem' := by
    apply Flow.Exec.line
    simp (config := {decide := true}) [Op.effect,b,a,Function.update,mem']
  have hd : Flow.Exec pub value (.line (.publicWord 2 1)) b mem' [.tick] out mem' := .line rfl
  exact ⟨DemandPreparation.execute_return saveFlow pub 2 value mem mem' (saved target next value).events out
    (.seq ha (.seq hb (.seq hc hd))) rfl 4 le_rfl,rfl⟩

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

/-- Read the actual demands, select and store the grid row, read the same
demand words for the repetition count, then store it next to the row. -/
noncomputable def headers {d : ℕ} (order : Fin d ≃ D) (src base : BurstRAM.Word w)
    (mem : Memory w) (prepFuel : ℕ) : Option (List (Report w)) := do
  let rows := DemandGridRAM.fixedRows B
  let grid := DemandGridRAM.machine order p rows w
  let g ← execute grid.program (6*d+(11*d+4)*B.grid.demands.toList.length+8)
    (grid.program.start src) mem []
  let row ← g.result
  let m₁ := after mem g.events
  let sr ← save base src row m₁
  let src' ← sr.result
  let m₂ := after m₁ sr.events
  let reps := DemandPreparation.repetitionMachine order p B.scale w
  let r ← execute reps.program prepFuel (reps.program.start src') m₂ []
  let u ← r.result
  let su ← save (base+1) (base+2) u (after m₂ r.events)
  return [g,sr,r,su]

/-- Generated descriptor headers use adjacent external words. -/
def withHeaders (mem : Memory w) (base row u : BurstRAM.Word w) : Memory w :=
  writeMemory (writeMemory mem base row) (base+1) u

theorem demands_write {d : ℕ} {X : Type*} (order : Fin d ≃ X) (src base row : BurstRAM.Word w)
    (mem : Memory w) (hsrc : src.val+d ≤ 2^w) (hsep : src.val+d ≤ base.val ∨ base.val < src.val) :
    DemandPreparation.demandAt order src (writeMemory mem base row) =
      DemandPreparation.demandAt order src mem := by
  funext e
  obtain ⟨i,rfl⟩ := order.surjective e
  rw [DemandPreparation.demandAt_address _ _ _ hsrc, DemandPreparation.demandAt_address _ _ _ hsrc]
  have hne : src.val+i.val ≠ base.val := by have := i.isLt; omega
  simp [writeMemory,hne]

theorem headers_native {d : ℕ} (order : Fin d ≃ D) (hp : ∀ i, 0 < p i) :
    ∃ K : ℕ, ∀ M w, K+4*Nat.clog 2 (M+1) ≤ w → ∀ (src base : BurstRAM.Word w) (mem : Memory w),
      src.val+d ≤ 2^w → (src.val+d ≤ base.val ∨ base.val < src.val) →
      (∀ i, DemandPreparation.demandAt order src mem i ≤ M) →
      let demand := DemandPreparation.demandAt order src mem
      let fuel := 6*d + 7*((∑ i, MotifAdmission.weight p i).size + 2*Nat.clog 2 (M+1)) + 10
      ∃ (row u : BurstRAM.Word w) (gs rs : List (Event w)),
        B.grid.demands.toList[row.val]? = some (demandGrid B hp demand).val ∧ u.val = repetitions B demand ∧
        headers B order src base mem fuel =
          some [⟨gs,some row⟩, saved base src row, ⟨rs,some u⟩, saved (base+1) (base+2) u] ∧
        after mem gs = mem ∧ after (writeMemory mem base row) rs = writeMemory mem base row ∧
        choiceBits gs = [] ∧ choiceBits rs = [] ∧ countProbes gs ≤ d+B.grid.demands.toList.length*d ∧
        countProbes rs = d ∧ gs.length < 6*d+(11*d+4)*B.grid.demands.toList.length+8 ∧ rs.length < fuel := by
  let table := B.grid.demands.toList
  let rows := DemandGridRAM.fixedRows B
  obtain ⟨kg,hg⟩ := DemandGridRAM.native order p rows
  obtain ⟨kr,hr⟩ := DemandPreparation.repetition_native order p B.scale B.scale_pos
  obtain ⟨ku,hu⟩ := MotifChoiceRAM.native_word_fit p q B.scale B.scale_pos B.radius
  let K := max table.length.size (max ku (max kg kr))
  refine ⟨K,fun M w hW src base mem hsrc hsep hD => ?_⟩
  have hmax₁ := le_max_left table.length.size (max ku (max kg kr))
  have hmax₂ := le_max_right table.length.size (max ku (max kg kr))
  have hmax₃ := le_max_left ku (max kg kr)
  have hmax₄ := le_max_right ku (max kg kr)
  have hmax₅ := le_max_left kg kr
  have hmax₆ := le_max_right kg kr
  dsimp [K] at hW
  let b := DemandPreparation.demandAt order src mem
  let idx := GridRAM.firstRow p b rows
  let row : BurstRAM.Word w := Fin.ofNat _ idx
  let u : BurstRAM.Word w := Fin.ofNat _ (repetitions B b)
  let m₂ := writeMemory mem base row
  obtain ⟨gs,hgr,hgb,hgp,hgm,hgl⟩ := hg M w (by omega) src mem hD
  have hi : idx < 2^w := (List.findIdx_le_length (xs := List.ofFn rows) (p := _)).trans_lt
    (by rw [List.length_ofFn]; exact Nat.size_le.mp (show table.length.size ≤ w by omega))
  have hz := GridRAM.firstRow_getElem? p b rows
  rw [show List.ofFn rows = table from DemandGridRAM.fixedRows_list B,selectGrid_eq B hp b] at hz
  have he : DemandPreparation.demandAt order src m₂ = b := demands_write order src base row mem hsrc hsep
  obtain ⟨rs,hrr,hrb,hrp,hrm,hrl⟩ := hr M w (by omega) src m₂ (he ▸ hD)
  have uf := (hu M b hD).1
  have huv : u.val = repetitions B b := Nat.mod_eq_of_lt
    (uf.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨row,u,gs,rs,?_,huv,?_,hgm,hrm,hgb,hrb,hgp,hrp,hgl,by omega⟩
  · rw [show row.val = idx from Nat.mod_eq_of_lt hi]
    exact hz
  · dsimp only [rows] at hgr
    rw [he] at hrr
    let fuel := 6*d + 7*((∑ i, MotifAdmission.weight p i).size + 2*Nat.clog 2 (M+1)) + 10
    change execute _ fuel _ m₂ [] = some ⟨rs,some u⟩ at hrr
    change headers B order src base mem fuel = _
    unfold headers
    simp only [hgr, bind, Option.bind_some, hgm]
    change ((save base src row mem).bind _) = _
    rw [(save_native base src row mem).1]
    simp only [Option.bind_some, saved]
    change ((execute _ fuel _ m₂ []).bind _) = _
    rw [hrr]
    simp only [Option.bind_some]
    change ((save (base+1) (base+2) u (after m₂ rs)).bind _) = _
    rw [hrm,(save_native (base+1) (base+2) u m₂).1]
    rfl


/-- Execute the five descriptor calls and keep their reports in order. The
payload call reads its own repetition word from the preceding record cell. -/
noncomputable def run {d n : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S) (src base : BurstRAM.Word w)
    (mem : Memory w) (prepFuel : ℕ) (bits : List Bool) : Option (List (Report w)) := do
  let hs ← headers B order src base mem prepFuel
  let payload ← endState (some src) hs
  let m := after mem (eventLog hs)
  let prog := PayloadWrite.storedMachine B supply w
  let choice ← execute prog.program (PayloadWrite.storedFuel B n w) (prog.program.start payload) m bits
  return hs ++ [choice]

def headerReports (src base row u : BurstRAM.Word w) (gs rs : List (Event w)) : List (Report w) :=
  [⟨gs,some row⟩,saved base src row,⟨rs,some u⟩,saved (base+1) (base+2) u]

theorem after_append (m : Memory w) (es fs : List (Event w)) :
    after m (es ++ fs) = after (after m es) fs := List.foldl_append

theorem headerMemory (src base row u : BurstRAM.Word w) (gs rs : List (Event w))
    (mem : Memory w) (hg : after mem gs = mem)
    (hr : after (writeMemory mem base row) rs = writeMemory mem base row) :
    after mem (eventLog (headerReports src base row u gs rs)) = withHeaders mem base row u := by
  simp only [headerReports,eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [after_append, hg, after_append]
  change after (writeMemory mem base row) (rs ++ _) = _
  rw [after_append, hr]; rfl

/-- The descriptor memory image contains precisely the two headers and the
selected integer vector. All other external addresses retain their input. -/
def recordMemory {n : ℕ} (mem : Memory w) (base row u : BurstRAM.Word w) (supply : Fin n ≃ S)
    (v : S → ℕ) : Memory w :=
  PayloadWrite.overlay (withHeaders mem base row u) (base+2).val (List.ofFn fun i => (v (supply i) : BurstRAM.Word w))


omit [Fintype S] in
/-- Read the physical fields of a term record. The layout is the rounded-grid
index, the repetition count, and then the outer supply coordinates in order. -/
theorem recordMemory_fields {n : ℕ} (mem : Memory w) (base row u : BurstRAM.Word w)
    (supply : Fin n ≃ S) (v : S → ℕ) (hfit : base.val + 2 + n < 2^w) :
    let m := recordMemory mem base row u supply v
    m base.val = row ∧ m (base.val+1) = u ∧
      (∀ i, m (base.val+2+i.val) = (v (supply i) : BurstRAM.Word w)) ∧
      ∀ j, j < base.val ∨ base.val+2+n ≤ j → m j = mem j := by
  let vec := fun i => (v (supply i) : BurstRAM.Word w)
  let m := withHeaders mem base row u
  have htwo : 2 < 2^w := by omega
  have hone : 1 < 2^w := by omega
  have one : (base+1).val = base.val+1 := by
    rw [Fin.val_add, show (1 : BurstRAM.Word w).val = 1 from Nat.mod_eq_of_lt hone, Nat.mod_eq_of_lt (by omega)]
  have two : (base+2).val = base.val+2 := by
    rw [Fin.val_add, show (2 : BurstRAM.Word w).val = 2 from Nat.mod_eq_of_lt htwo, Nat.mod_eq_of_lt (by omega)]
  dsimp only [recordMemory]
  rw [two]
  refine ⟨?_,?_,PayloadWrite.overlay_slot m (base.val+2) vec,?_⟩
  · rw [PayloadWrite.overlay_outside m (base.val+2) vec base.val (Or.inl (by omega))]
    simp [m,withHeaders,writeMemory,one]
  · rw [PayloadWrite.overlay_outside m (base.val+2) vec (base.val+1) (Or.inl (by omega))]
    simp [m,withHeaders,writeMemory,one]
  · intro j hj
    rw [PayloadWrite.overlay_outside m (base.val+2) vec j (by omega)]
    simp [m,withHeaders,writeMemory,one,show j ≠ base.val by omega,show j ≠ base.val+1 by omega]

/-- The native term phase produces exactly one external-memory descriptor for
each stream admitted by the motif. The two headers, every payload word, all
five reports and the probe allowance are accounted for on each admitted path. -/
theorem run_spec {d n : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∃ K : ℕ, ∀ M w, K+4*Nat.clog 2 (M+1) ≤ w → ∀ (src base : BurstRAM.Word w) (mem : Memory w),
      src.val+d ≤ 2^w → base.val+2+n < 2^w →
      (src.val+d ≤ base.val ∨ base.val+2+n ≤ src.val) →
      (∀ i, DemandPreparation.demandAt order src mem i ≤ M) →
      let demand := DemandPreparation.demandAt order src mem
      let fuel := 6*d + 7*((∑ i, MotifAdmission.weight p i).size + 2*Nat.clog 2 (M+1)) + 10
      ∃ (hw : outerCap B demand < 2^w) (row u : BurstRAM.Word w),
        B.grid.demands.toList[row.val]? = some (demandGrid B hp demand).val ∧ u.val = repetitions B demand ∧
        (∀ bits, (run B order supply src base mem fuel bits).isSome ↔
          ∃ v, (outerReader B supply hq demand w hw).read bits = some (v, [])) ∧
        ∀ v, ∃ reports, run B order supply src base mem fuel ((outerReader B supply hq demand w hw).encode v) =
          some reports ∧ reports.length = 5 ∧ after mem (eventLog reports) = recordMemory mem base row u supply v.val ∧
          branchPaths reports = [[],[],[],[],(outerReader B supply hq demand w hw).encode v] ∧
          countProbes (eventLog reports) ≤ d+B.grid.demands.toList.length*d+d+n+3 ∧
          (eventLog reports).length ≤ 6*d+(11*d+4)*B.grid.demands.toList.length+8 +
            fuel + 8 + PayloadWrite.storedFuel B n w := by
  obtain ⟨kh,hh⟩ := headers_native B order hp
  obtain ⟨kv,hv⟩ := PayloadWrite.stored_outer_paths B supply hq
  refine ⟨max kh kv,fun M w hW src base mem hsrc hbase hsep hD => ?_⟩
  have hk₁ := le_max_left kh kv
  have hk₂ := le_max_right kh kv
  let demand := DemandPreparation.demandAt order src mem
  let fuel := 6*d + 7*((∑ i, MotifAdmission.weight p i).size + 2*Nat.clog 2 (M+1)) + 10
  obtain ⟨row,u,gs,rs,hrow,hu,header,hgm,hrm,hgb,hrb,hgp,hrp,hgl,hrl⟩ :=
    hh M w (by omega) src base mem hsrc (by omega) hD
  let hs := headerReports src base row u gs rs
  let dst := base+2
  let m := withHeaders mem base row u
  change headers B order src base mem fuel = some hs at header
  have hm : after mem (eventLog hs) = m := headerMemory src base row u gs rs mem hgm hrm
  have hd : dst.val = base.val+2 := by
    have two : 2 < 2^w := by omega
    change (base+2).val = _
    rw [Fin.val_add, show (2 : BurstRAM.Word w).val = 2 from Nat.mod_eq_of_lt two, Nat.mod_eq_of_lt (by omega)]
  have hsub : dst-1 = base+1 := by dsimp [dst] <;> ring
  have hread : (m (dst-1).val).val = repetitions B demand := by simp [hsub,m,withHeaders,writeMemory,hu,demand]
  obtain ⟨hw,har,paths⟩ := hv M demand hD w (by omega) dst m (by omega) hread
  let prog := PayloadWrite.storedMachine B supply w
  let read (bits : List Bool) := execute prog.program (PayloadWrite.storedFuel B n w) (prog.program.start dst) m bits
  have reduce (bits : List Bool) : run B order supply src base mem fuel bits = (read bits).map (hs ++ [·]) := by
    simp only [run, header, bind, Option.bind_some, show endState (some src) hs = some dst from rfl, hm, pure]
    change ((read bits).bind fun r => some (hs ++ [r])) = _
    cases read bits <;> rfl
  refine ⟨hw,row,u,hrow,hu,fun bits => ?_,fun v => ?_⟩
  · change (run B order supply src base mem fuel bits).isSome ↔ _
    rw [reduce,Option.isSome_map]
    exact har bits
  · obtain ⟨es,he,hmem,hp,hes,hb⟩ := paths v
    change read _ = some ⟨es,none⟩ at he
    refine ⟨hs ++ [⟨es,none⟩],?_,rfl,?_,?_,?_,?_⟩
    · change run B order supply src base mem fuel _ = _
      rw [reduce, he]; rfl
    · rw [show eventLog (hs ++ [⟨es,none⟩]) = eventLog hs ++ es by simp [eventLog],
        after_append, hm]
      exact hmem
    · simp [hs,headerReports,branchPaths,saved,choiceBits,hgb,hrb,hb,demand]
    · simp [hs,headerReports,eventLog,DemandPreparation.probes_append,saved,countProbes,hrp,hp]
      simp only [Finset.length_toList] at hgp
      omega
    · change (eventLog (hs ++ [⟨es,none⟩])).length ≤ 6*d+(11*d+4)*B.grid.demands.toList.length+8 + fuel + 8 + _
      simp [hs,headerReports,eventLog,saved]
      simp only [Finset.length_toList] at hgl
      change rs.length < fuel at hrl
      omega

end CompressorRecords.TermRecord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermRecordScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.bitField_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.pair_length _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

/-- The rows may have arbitrary identifiers. Demand words are read-only and
term rows have two headers followed by the supply coordinates. -/
structure Layout (m d n w : ℕ) where
  /-- First address of the contiguous input demand widths for each motif. -/
  source : Fin m → BurstRAM.Word w
  /-- First address of the disjoint output term descriptor for each motif. -/
  base : Fin m → BurstRAM.Word w
  sourceFits : ∀ i, (source i).val + d ≤ 2^w
  termFits : ∀ i, (base i).val + 2 + n < 2^w
  separate : ∀ i j, (source j).val + d ≤ (base i).val ∨ (base i).val + 2+n ≤ (source j).val
  different : ∀ i j, i ≠ j →
    (base j).val + 2+n ≤ (base i).val ∨ (base i).val + 2+n ≤ (base j).val

/-- The address lies outside the grid index, repetition count, and payload columns of motif
`i`'s descriptor. -/
def Layout.Outside (L : Layout m d n w) (i : Fin m) (x : ℕ) : Prop :=
  x < (L.base i).val ∨ (L.base i).val + 2+n ≤ x

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable (order : Fin d ≃ D) (supply : Fin n ≃ S) (L : Layout m d n w)

/-- Expected demand vectors of a pass, read from the given memory. -/
def Inputs (demand : Fin m → D → ℕ) (mem : Memory w) : Prop :=
  ∀ i, DemandPreparation.demandAt order (L.source i) mem = demand i

/-- Exact row contents for an individual motif. -/
def Fields (hp : ∀ i, 0 < p i) (demand : D → ℕ) (v : S → ℕ) (base : BurstRAM.Word w) (mem : Memory w) : Prop :=
  B.grid.demands.toList[(mem base.val).val]? = some (demandGrid B hp demand).val ∧
    (mem (base.val+1)).val = repetitions B demand ∧
    ∀ j, (mem (base.val+2+j.val)).val = v (supply j)

/-- Canonical branch bits for an individual descriptor. -/
def tape (demand : D → ℕ) (w : ℕ) (v : S → ℕ) : List Bool :=
  (List.ofFn fun i => PrimedCounter.digits (coordinateBits B demand w) (v (supply i))).flatten

theorem tape_eq (demand : D → ℕ) (hq : ∀ i, 0 < q i) (v : ↥(outerIndices B demand))
    (hw : outerCap B demand < 2^w) : (outerReader B supply hq demand w hw).encode v = tape B supply demand w v.val := by
  have he := (ChoiceReader.read_iff (outerReader B supply hq demand w hw) _ v []).mpr (List.append_nil _).symm
  simpa [tape] using (read_outer_iff B supply hq demand w hw _ [] v).mp he

/-- One uniform event budget and one probe budget apply to every motif in the pass. -/
noncomputable def eventsPerRow (d n w M : ℕ) := 6*d+(11*d+4)*B.grid.demands.toList.length+8 +
  prepFuel (p := p) d M+8+PayloadWrite.storedFuel B n w

/-- Execute the five reset calls at each visited motif, threading the physical
external memory and preserving every report in order. -/
noncomputable def walk (fuel : ℕ) (tapes : Fin m → List Bool) : List (Fin m) → Memory w → Option (List (Report w))
  | [], _ => some []
  | i :: is, mem => do
    let head ← TermRecord.run B order supply (L.source i) (L.base i) mem fuel (tapes i)
    let tail ← walk fuel tapes is (after mem (eventLog head))
    return head ++ tail

structure Visit (hp : ∀ i, 0 < p i) (demand : D → ℕ) (i : Fin m) (v : S → ℕ)
    (M : ℕ) (initial : Memory w) (rs : List (Report w)) : Prop where
  fields : Fields B supply hp demand v (L.base i) (after initial (eventLog rs))
  frame : ∀ x, L.Outside i x → after initial (eventLog rs) x = initial x
  length : rs.length = 5
  bits : branchPaths rs = [[],[],[],[],tape B supply demand w v]
  probes : countProbes (eventLog rs) ≤ probesPerRow B d n
  steps : (eventLog rs).length ≤ eventsPerRow B d n w M

def Ready (hp : ∀ i, 0 < p i) (demand : Fin m → D → ℕ) (M : ℕ) : Prop :=
  ∀ (mem : Memory w), Inputs order L demand mem → ∀ i,
    let call := TermRecord.run B order supply (L.source i) (L.base i) mem (prepFuel (p := p) d M)
    (∀ bs, (call bs).isSome ↔ ∃ v : ↥(outerIndices B (demand i)), bs = tape B supply (demand i) w v.val) ∧
    ∀ v : ↥(outerIndices B (demand i)), ∃ rs, call (tape B supply (demand i) w v.val) = some rs ∧
      Visit B supply L hp (demand i) i v.val M mem rs

theorem ready (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∃ K : ℕ, ∀ m M w, K+4*Nat.clog 2 (M+1) ≤ w → ∀ (L : Layout m d n w) (demand : Fin m → D → ℕ),
      (∀ i e, demand i e ≤ M) → Ready B order supply L hp demand M := by
  obtain ⟨K,hK⟩ := TermRecord.run_spec B order supply hp hq
  refine ⟨K,fun m M w hW L demand hD mem hmem i => ?_⟩
  have hd := hmem i
  have all := hK M w hW (L.source i) (L.base i) mem (L.sourceFits i) (L.termFits i) (L.separate i i) (hd ▸ hD i)
  dsimp only at all
  rw [hd] at all
  obtain ⟨hw,row,u,hr,hu,hs,complete⟩ := all
  dsimp only
  constructor
  · intro bits
    unfold prepFuel
    rw [hs]
    exact exists_congr fun v => by rw [ChoiceReader.read_iff, List.append_nil, tape_eq B supply _ hq v hw]
  · intro v
    obtain ⟨rs,he,hlen,hm,hbs,hps,hst⟩ := complete v
    rw [tape_eq B supply _ hq v hw] at he hbs
    obtain ⟨hrow,hrp,hv,hframe⟩ := TermRecord.recordMemory_fields mem (L.base i) row u supply v.val (L.termFits i)
    refine ⟨rs,he,⟨?_,fun x hx => hm ▸ hframe x hx,hlen,hbs,hps,hst⟩⟩
    unfold Fields
    rw [hm,hrow,hrp]
    refine ⟨hr,hu,fun j => ?_⟩
    rw [hv, Fin.val_natCast]
    exact Nat.mod_eq_of_lt ((MotifAdmission.payload_le_cap q hq _ _ _ _
      ((mem_outerIndices_iff B hq _ _).mp v.property) _).trans_lt hw)

omit [Fintype D] in
theorem inputs_after {demand : Fin m → D → ℕ} {mem next : Memory w} (h : Inputs order L demand mem)
    (i : Fin m) (hf : ∀ x, L.Outside i x → next x = mem x) : Inputs order L demand next := by
  intro j
  rw [← h j]
  funext e
  obtain ⟨a,rfl⟩ := order.surjective e
  rw [DemandPreparation.demandAt_address _ _ _ (L.sourceFits j), DemandPreparation.demandAt_address _ _ _ (L.sourceFits j),hf]
  rcases L.separate i j with hl | hr
  · left; have := a.isLt; omega
  · right; omega

theorem otherFields {demand : D → ℕ} {hp : ∀ i, 0 < p i} {v : S → ℕ} {i : Fin m}
    {mem next : Memory w} (h : Fields B supply hp demand v (L.base i) mem)
    (hf : ∀ x, ¬ L.Outside i x → next x = mem x) : Fields B supply hp demand v (L.base i) next := by
  obtain ⟨hg,hr,hv⟩ := h
  have inside (j : ℕ) (hj : j < 2+n) : ¬ L.Outside i ((L.base i).val+j) := by unfold Layout.Outside; omega
  constructor
  · rwa [hf _ (by simpa using inside 0 (by omega))]
  · constructor
    · rwa [hf _ (inside 1 (by omega))]
    · intro j
      rw [hf _ (by simpa [Nat.add_assoc] using inside (2+j.val) (by have := j.isLt; omega))]
      exact hv j


structure Result (hp : ∀ i, 0 < p i) (demand : Fin m → D → ℕ) (v : Choices B demand)
    (ids : List (Fin m)) (M : ℕ) (initial : Memory w) (rs : List (Report w)) : Prop where
  fields : ∀ i ∈ ids, Fields B supply hp (demand i) (v i).val (L.base i) (after initial (eventLog rs))
  frame : ∀ x, (∀ i ∈ ids, L.Outside i x) → after initial (eventLog rs) x = initial x
  length : rs.length = ids.length*5
  bits : branchPaths rs = ids.flatMap (fun i => [[],[],[],[],tape B supply (demand i) w (v i).val])
  probes : countProbes (eventLog rs) ≤ ids.length * probesPerRow B d n
  steps : (eventLog rs).length ≤ ids.length * eventsPerRow B d n w M

theorem walk_selected {hp : ∀ i, 0 < p i} {demand : Fin m → D → ℕ} {M : ℕ}
    (hready : Ready B order supply L hp demand M) (v : Choices B demand) (ids : List (Fin m))
    (hnd : ids.Nodup) (mem : Memory w) (hin : Inputs order L demand mem) :
    ∃ rs, walk B order supply L (prepFuel (p := p) d M) (fun i => tape B supply (demand i) w (v i).val)
      ids mem = some rs ∧ Result B supply L hp demand v ids M mem rs := by
  induction ids generalizing mem with
  | nil => exact ⟨[],rfl,⟨by simp,fun _ _ => rfl,rfl,rfl,by simp [eventLog,countProbes],by simp [eventLog]⟩⟩
  | cons i ids ih =>
    obtain ⟨hi,hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨head,hhead,hh⟩ := (hready mem hin i).2 (v i)
    let mid := after mem (eventLog head)
    obtain ⟨tail,htail,ht⟩ := ih hnd' mid (inputs_after order L hin i hh.frame)
    let final := after mid (eventLog tail)
    have he : after mem (eventLog (head ++ tail)) = final := by simp [eventLog,after,final,mid]
    dsimp only [mid] at htail
    refine ⟨head++tail,by simp [walk,hhead,htail],⟨?_,?_,?_,?_,?_,?_⟩⟩
    · intro j hj
      rw [he]
      rcases List.mem_cons.mp hj with hij | h
      · subst j
        apply otherFields B supply L hh.fields
        intro x hx
        apply ht.frame x
        intro j hj
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        have hsep := L.different i j hne
        unfold Layout.Outside at *
        omega
      · exact ht.fields j h
    · intro x hx
      rw [he]
      exact (ht.frame x (fun j hj => hx j (List.mem_cons_of_mem _ hj))).trans (hh.frame x (hx i (by simp)))
    · simp only [List.length_append,List.length_cons,hh.length,ht.length,Nat.succ_mul]; omega
    · rw [show branchPaths (head ++ tail) = branchPaths head ++ branchPaths tail from List.map_append,hh.bits,ht.bits,List.flatMap_cons]
    · rw [show eventLog (head++tail) = eventLog head ++ eventLog tail from List.flatMap_append,DemandPreparation.probes_append]
      simpa only [List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add hh.probes ht.probes
    · rw [show eventLog (head++tail) = eventLog head ++ eventLog tail from List.flatMap_append,List.length_append]
      simpa only [List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add hh.steps ht.steps

theorem walk_sound {hp : ∀ i, 0 < p i} {demand : Fin m → D → ℕ} {M : ℕ}
    (hready : Ready B order supply L hp demand M) (tapes : Fin m → List Bool) (ids : List (Fin m))
    (mem : Memory w) (hin : Inputs order L demand mem) (rs : List (Report w))
    (hr : walk B order supply L (prepFuel (p := p) d M) tapes ids mem = some rs) :
    ∀ i ∈ ids, ∃ v : ↥(outerIndices B (demand i)), tapes i = tape B supply (demand i) w v.val := by
  induction ids generalizing mem rs with
  | nil => simp
  | cons i ids ih =>
    cases hh : TermRecord.run B order supply (L.source i) (L.base i) mem (prepFuel (p := p) d M) (tapes i) with
    | none => simp [walk,hh] at hr
    | some head =>
      let mid := after mem (eventLog head)
      cases ht : walk B order supply L (prepFuel (p := p) d M) tapes ids mid with
      | none => simp [walk,hh,mid,ht] at hr
      | some tail =>
        obtain ⟨v,hv⟩ := ((hready mem hin i).1 (tapes i)).mp (by rw [hh]; rfl)
        obtain ⟨head',hh',hfield⟩ := (hready mem hin i).2 v
        rw [← hv,hh] at hh'
        cases Option.some.inj hh'
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨v,hv⟩
        · exact ih mid (inputs_after order L hin i hfield.frame) tail ht j hj

theorem tape_inj {hp : ∀ i, 0 < p i} {demand : Fin m → D → ℕ} {M : ℕ}
    (hready : Ready B order supply L hp demand M) (mem : Memory w) (hin : Inputs order L demand mem)
    (i : Fin m) {v v' : ↥(outerIndices B (demand i))}
    (h : tape B supply (demand i) w v.val = tape B supply (demand i) w v'.val) : v = v' := by
  obtain ⟨rs,hr,hv⟩ := (hready mem hin i).2 v
  obtain ⟨rs',hr',hv'⟩ := (hready mem hin i).2 v'
  rw [h,hr'] at hr
  cases Option.some.inj hr
  apply Subtype.ext
  funext e
  obtain ⟨j,rfl⟩ := supply.surjective e
  exact ((hv.fields.2.2 j).symm.trans (hv'.fields.2.2 j))

/-- The full pass has exactly the admissible term choices as successful
streams. Every output row survives to the end of the pass, and outside all
term rows the external memory is preserved. -/
theorem run_spec (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∃ K : ℕ, ∀ m M w, K+4*Nat.clog 2 (M+1) ≤ w → ∀ (L : Layout m d n w) (demand : Fin m → D → ℕ),
      (∀ i e, demand i e ≤ M) → ∀ (mem : Memory w), Inputs order L demand mem →
      let fuel := prepFuel (p := p) d M
      let run := fun tapes => walk B order supply L fuel tapes (List.finRange m) mem
      (∀ tapes, (run tapes).isSome ↔ ∃! v : Choices B demand,
        tapes = fun i => tape B supply (demand i) w (v i).val) ∧
      ∀ v : Choices B demand, ∃ rs, run (fun i => tape B supply (demand i) w (v i).val) = some rs ∧
        (∀ i, Fields B supply hp (demand i) (v i).val (L.base i) (after mem (eventLog rs))) ∧
        (∀ x, (∀ i, L.Outside i x) → after mem (eventLog rs) x = mem x) ∧
        rs.length = m*5 ∧ branchPaths rs = (List.finRange m).flatMap
          (fun i => [[],[],[],[],tape B supply (demand i) w (v i).val]) ∧
        countProbes (eventLog rs) ≤ m*probesPerRow B d n ∧ (eventLog rs).length ≤ m*eventsPerRow B d n w M := by
  obtain ⟨K,hK⟩ := ready B order supply hp hq
  refine ⟨K,fun m M w hW L demand hD mem hin => ?_⟩
  have hR := hK m M w hW L demand hD
  have full v := walk_selected B order supply L hR v (List.finRange m) (List.nodup_finRange _) mem hin
  dsimp only
  constructor
  · intro tapes
    constructor
    · intro h
      obtain ⟨rs,hr⟩ := Option.isSome_iff_exists.mp h
      have witness (i : Fin m) := walk_sound B order supply L hR tapes (List.finRange m) mem hin rs hr i (by simp)
      choose v hv using witness
      refine ⟨v,funext hv,fun z hz => ?_⟩
      funext i
      exact tape_inj B order supply L hR mem hin i ((congrFun hz i).symm.trans (hv i))
    · rintro ⟨v,rfl,_⟩
      obtain ⟨rs,hr,_⟩ := full v
      exact Option.isSome_iff_exists.mpr ⟨rs,hr⟩
  · intro v
    obtain ⟨rs,hr,hs⟩ := full v
    exact ⟨rs,hr,fun i => hs.fields i (by simp),fun x h => hs.frame x (fun i _ => h i),
      by simpa using hs.length,hs.bits,by simpa using hs.probes,by simpa using hs.steps⟩

end CompressorRecords.TermRecordScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorker
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed native worker for a strided motif scan

One call starts at the current motif ordinal. Its address prelude_ multiplies
the ordinal by each of the two strides. The grid search, repetition routine
and payload writer have disjoint reset register banks. Between them two native
stores save the grid and repetition results in the row just computed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM PrimedCounter
open scoped Fin.CommRing

variable {w n g r k : ℕ}

/-- Assemble the four public operand banks in the order used by the fused term worker. -/
def words (addr : Fin 4 → Word w) (grid : Fin g → Word w) (reps : Fin r → Word w) (payload : Fin k → Word w) :
    Fin (Ports g r k) → Word w := Fin.append addr (Fin.append grid (Fin.append reps payload))

theorem addr_words (a : Fin 4 → Word w) (x : Fin g → Word w) (y : Fin r → Word w) (z : Fin k → Word w) :
    words a x y z ∘ addrPort = a := by funext i; simp [words,addrPort]
theorem grid_words (a : Fin 4 → Word w) (x : Fin g → Word w) (y : Fin r → Word w) (z : Fin k → Word w) :
    words a x y z ∘ gridPort = x := by funext i; simp [words,gridPort]
theorem rep_words (a : Fin 4 → Word w) (x : Fin g → Word w) (y : Fin r → Word w) (z : Fin k → Word w) :
    words a x y z ∘ repPort = y := by funext i; simp [words,repPort]
theorem payload_words (a : Fin 4 → Word w) (x : Fin g → Word w) (y : Fin r → Word w) (z : Fin k → Word w) :
    words a x y z ∘ payloadPort = z := by funext i; simp [words,payloadPort]

/-- Address of motif `j`'s input demand row computed from the input base and stride. -/
def source (addr : Fin 4 → Word w) (j : Word w) := j * addr 1 + addr 0
/-- Address of motif `j`'s output term record computed from the output base and stride. -/
def base (addr : Fin 4 → Word w) (j : Word w) := j * addr 3 + addr 2

theorem prelude_exec (a : Fin 4 → Word w) (j : Word w) (m : Memory w) :
    ∃ out, Flow.Exec a j prelude_ (fun _ => 0) m (List.replicate 13 .tick) out m ∧
      out 1 = source a j ∧ out 2 = base a j ∧ out 3 = base a j + 1 ∧
      out 4 = base a j + 2 ∧ out 5 = j+1 := by
  let dst := base a j
  let out : Regs w 7 := ![j,source a j,dst,dst+1,dst+2,j+1,1]
  refine ⟨out,?_,rfl,rfl,rfl,rfl,rfl⟩
  unfold prelude_
  repeat' apply Flow.Exec.seq (.line rfl)
  apply Flow.Exec.line
  simp (config := {decide := true}) [Op.effect,BinaryOp.eval,Function.update,source,base,out,dst]
  funext i
  fin_cases i <;> simp (config := {decide := true}) [Function.update]
  ring

/-- The only external writes beyond the payload are the row index and the
repetition header. The thirteen address operations consume private ticks. -/
def headerLog (dst row u : Word w) (gs rs : List (Event w)) :=
  List.replicate 13 .tick ++ gs ++ [.write dst row] ++ rs ++ [.write (dst+1) u]

theorem prepared {grid : Flow 8 g} {reps : Flow 8 r} (n : ℕ)
    (a : Fin 4 → Word w) (x : Fin g → Word w) (y : Fin r → Word w) (z : Fin k → Word w)
    (j : Word w) (m mg mr : Memory w) (gs rs : List (Event w))
    (G R : Regs w 8)
    (hg : Flow.Exec x (source a j) grid (fun _ => 0) m gs G mg)
    (hr : Flow.Exec y (source a j) reps (fun _ => 0) (writeMemory mg (base a j) (G 1)) rs R mr) :
    ∃ out, Flow.Exec (words a x y z) j (headerCode n grid reps k) (fun _ => 0) m
      (headerLog (base a j) (G 1) (R 2) gs rs) out (writeMemory mr (base a j+1) (R 2)) ∧
      out ∘ payloadReg n = (fun _ => 0) ∧ out (headReg n 4) = base a j+2 ∧ out (headReg n 5) = j+1 := by
  let pub := words a x y z
  obtain ⟨h,hpre,hs,hd,hd1,hd2,hn⟩ := prelude_exec a j m
  obtain ⟨h',hinit,hH,oH⟩ := liftExec (headReg n) addrPort pub ((addr_words a x y z) ▸ hpre)
    (fun _ => 0) rfl
  have hHi i : h' (headReg n i) = h i := congrFun hH i
  have h0 i : h' (gridReg n i) = 0 := oH _ (outRange fun _ => head_left.symm)
  obtain ⟨g',hgrid,hG,oG⟩ := Rebased.liftExec (state := j) (gridReg n) gridPort (headReg n 1)
    (outRange fun _ => head_left) pub ((grid_words a x y z) ▸ hg) h' (funext h0) ((hHi 1).trans hs)
  have gHead i : g' (headReg n i) = h i := (oG _ (outRange fun _ => head_left)).trans (hHi i)
  have g₁ : g' (gridReg n 1) = G 1 := congrFun hG 1
  have store₁ : Flow.Exec pub j (.line (.write (headReg n 2) (gridReg n 1))) g' mg
      [.write (base a j) (G 1)] g' (writeMemory mg (base a j) (G 1)) := by
    apply Flow.Exec.line; simp only [Op.effect,gHead,hd,g₁]
  have g0 i : g' (repReg n i) = 0 :=
    (oG _ (outRange fun _ => grid_left.symm)).trans (oH _ (outRange fun _ => head_rep.symm))
  obtain ⟨r',hreps,hR,oR⟩ := Rebased.liftExec (state := j) (repReg n) repPort (headReg n 1)
    (outRange fun _ => head_rep) pub ((rep_words a x y z) ▸ hr) g' (funext g0) ((gHead 1).trans hs)
  have rHead i : r' (headReg n i) = h i := (oR _ (outRange fun _ => head_rep)).trans (gHead i)
  have r₂ : r' (repReg n 2) = R 2 := congrFun hR 2
  have store₂ : Flow.Exec pub j (.line (.write (headReg n 3) (repReg n 2))) r' mr
      [.write (base a j+1) (R 2)] r' (writeMemory mr (base a j+1) (R 2)) := by
    apply Flow.Exec.line; simp only [Op.effect,rHead,hd1,r₂]
  have r0 i : r' (payloadReg n i) = 0 := (oR _ (outRange fun _ => payload_rep.symm)).trans
    ((oG _ (outRange fun _ => payload_grid.symm)).trans (oH _ (outRange fun _ => payload_head.symm)))
  refine ⟨r',?_,funext r0,(rHead 4).trans hd2,(rHead 5).trans hn⟩
  simpa only [headerCode,headerLog,List.append_assoc] using
    (Flow.Exec.seq hinit (.seq hgrid (.seq store₁ (.seq hreps store₂))))

theorem fixedPrefix {R K : ℕ} {pub : Fin K → Word w} {st : Word w} {a : Flow R K}
    {start m es rs m' fs out last}
    (he : Flow.Exec pub st a start m es rs m') (bits : choiceBits es = [])
    (other : Flow.Exec pub st a start m fs out last) : fs = es ∧ out = rs ∧ last = m' := by
  have reports (res : Option (Fin R)) :
      (⟨es,res.map rs⟩ : Report w) = ⟨fs,res.map out⟩ := by
    have one := (Flow.template_execute_iff a res pub st (fun _ => 0) start m (es.length+1) []
      ⟨es,res.map rs⟩).mpr ⟨rs,m',he,rfl,Nat.lt_succ_self _,bits⟩
    have two := (Flow.template_execute_iff a res pub st (fun _ => 0) start m (fs.length+1) (choiceBits fs)
      ⟨fs,res.map out⟩).mpr ⟨out,last,other,rfl,Nat.lt_succ_self _,rfl⟩
    exact (execute_prefix_unique (suffix := choiceBits fs) one two).2
  have logs := (congrArg Report.events (reports none)).symm
  refine ⟨logs,funext fun i => Option.some.inj (congrArg Report.result (reports (some i))).symm,?_⟩
  exact (Call.exec_memory other).symm.trans ((congrArg (after m) logs).trans (Call.exec_memory he))

/-- After the empty-choice prefix, the payload is executed on reset ordinary
registers with its computed base. Conversely every execution restricts to
one payload derivation with exactly its tape and memory effect. -/
theorem execute_iff {grid : Flow 8 g} {reps : Flow 8 r} (payload : Flow (6+n) k)
    (a : Fin 4 → Word w) (x : Fin g → Word w) (y : Fin r → Word w) (z : Fin k → Word w)
    (j : Word w) (m mg mr : Memory w) (gs rs : List (Event w)) (G R : Regs w 8)
    (hg : Flow.Exec x (source a j) grid (fun _ => 0) m gs G mg) (hgb : choiceBits gs = [])
    (hr : Flow.Exec y (source a j) reps (fun _ => 0) (writeMemory mg (base a j) (G 1)) rs R mr)
    (hrb : choiceBits rs = []) (cap : ℕ) (bs : List Bool) (rep : Report w) :
    let dst := base a j
    let pre := headerLog dst (G 1) (R 2) gs rs
    let mid := writeMemory mr (dst+1) (R 2)
    let T := ((pass grid reps payload).table.instantiate w (words a x y z)).program
    execute T cap (T.start j) m bs = some rep ↔
      ∃ vs V mv, Flow.Exec z (dst+2) payload (fun _ => 0) mid vs V mv ∧
        rep = ⟨pre++vs,some (j+1)⟩ ∧ pre.length+vs.length < cap ∧ choiceBits vs = bs := by
  dsimp only
  let pub := words a x y z
  let dst := base a j
  let pre := headerLog dst (G 1) (R 2) gs rs
  let mid := writeMemory mr (dst+1) (R 2)
  obtain ⟨prep,he,hzero,harg,hnext⟩ := prepared n a x y z j m mg mr gs rs G R hg hr
  have hn : choiceBits pre = [] := by simp [pre,headerLog,Flow.choiceBits_append,hgb,hrb,choiceBits,List.replicate_succ]
  change choiceBits (headerLog (base a j) (G 1) (R 2) gs rs) = [] at hn
  have core := Flow.template_execute_iff (code grid reps payload) (some (headReg n 5)) pub j (fun _ => 0)
    (fun _ => 0) m cap bs rep
  apply core.trans
  constructor
  · rintro ⟨out,last,run,result,size,tape⟩
    obtain ⟨fs,q,mq,vs,hfirst,hvs,hlog⟩ : ∃ fs q mq vs, Flow.Exec pub j (headerCode n grid reps k) (fun _ => 0) m fs q mq ∧
        Flow.Exec pub j (Rebased.code (payloadReg n) payloadPort (headReg n 4) payload) q mq vs out last ∧
        rep.events = fs++vs := by
      generalize h : rep.events = es at run
      cases run with | seq h₁ h₂ => exact ⟨_,_,_,_,h₁,h₂,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := fixedPrefix he hn hfirst
    obtain ⟨pay,away⟩ := Rebased.restrictExec (payloadReg n) payloadPort (headReg n 4)
      (outRange fun _ => payload_head) pub payload hvs
    rw [payload_words a x y z,harg,hzero] at pay
    refine ⟨vs,_,_,pay,?_,?_,?_⟩
    · cases rep with | mk es res =>
        simp only [Report.mk.injEq]; exact ⟨hlog,result.trans (congrArg some ((away _ (outRange fun _ => payload_head)).trans hnext))⟩
    · simpa only [hlog,List.length_append] using size
    · simpa only [hlog,Flow.choiceBits_append,hn,List.nil_append] using tape
  · rintro ⟨vs,V,mv,pay,rfl,size,tape⟩
    obtain ⟨out,body,_,away⟩ := Rebased.liftExec (state := j) (payloadReg n) payloadPort (headReg n 4)
      (outRange fun _ => payload_head) pub ((payload_words a x y z) ▸ pay) prep hzero harg
    refine ⟨out,mv,.seq he body,congrArg some ((away _ (outRange fun _ => payload_head)).trans hnext).symm,?_,?_⟩
    · simpa only [List.length_append] using size
    · simpa only [Flow.choiceBits_append,hn,List.nil_append] using tape

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.bitField_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.pair_length _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

noncomputable abbrev gridWords (order : Fin d ≃ D) (w : ℕ) :=
  (DemandGridRAM.machine order p (DemandGridRAM.fixedRows B) w).publicData

abbrev payloadWords (supply : Fin n ≃ S) (w : ℕ) := (PayloadWrite.storedMachine B supply w).publicData

theorem components (order : Fin d ≃ D) (src dst row u : BurstRAM.Word w) (mem : Memory w)
    (fuel : ℕ) (gs rs : List (Event w))
    (h : TermRecord.headers B order src dst mem fuel = some
      [⟨gs,some row⟩,TermRecord.saved dst src row,⟨rs,some u⟩,TermRecord.saved (dst+1) (dst+2) u])
    (hgm : after mem gs = mem)
    (hrm : after (writeMemory mem dst row) rs = writeMemory mem dst row) :
    ∃ G R, Flow.Exec (gridWords B order w) src (gridCode B order) (fun _ => 0) mem gs G mem ∧
      G 1 = row ∧ Flow.Exec (DemandPreparation.publicWords order p B.scale w) src
        (DemandPreparation.repetitionCall d) (fun _ => 0) (writeMemory mem dst row) rs R (writeMemory mem dst row) ∧
      R 2 = u := by
  let grid := DemandGridRAM.machine order p (DemandGridRAM.fixedRows B) w
  let gf := 6*d+(11*d+4)*B.grid.demands.toList.length+8
  let reps := DemandPreparation.repetitionMachine order p B.scale w
  unfold TermRecord.headers at h
  change (execute grid.program gf (grid.program.start src) mem []).bind _ = _ at h
  cases hg : execute grid.program gf (grid.program.start src) mem [] with
  | none => simp [hg] at h
  | some gr =>
    cases gr with | mk ge grow =>
    cases grow with
    | none => simp [hg,bind] at h
    | some v =>
      rw [hg] at h
      simp only [Option.bind_some,bind] at h
      rw [(TermRecord.save_native dst src v _).1] at h
      simp only [Option.bind_some,TermRecord.saved] at h
      let mid := writeMemory (after mem ge) dst v
      change (execute reps.program fuel (reps.program.start src) mid []).bind _ = _ at h
      cases hr : execute reps.program fuel (reps.program.start src) mid [] with
      | none => simp [hr] at h
      | some rr =>
        cases rr with | mk re ru =>
        cases ru with
        | none => simp [hr] at h
        | some u' =>
          rw [hr] at h
          simp only [Option.bind_some] at h
          rw [(TermRecord.save_native (dst+1) (dst+2) u' _).1] at h
          simp only [Option.bind_some,pure,Option.some.injEq,List.cons.injEq,Report.mk.injEq] at h
          obtain ⟨⟨rfl,hv⟩,_,⟨rfl,hu⟩,_⟩ := h
          cases hv
          cases hu
          dsimp only [mid] at hr
          rw [hgm] at hr
          obtain ⟨G,mG,eG,gval,_,_⟩ := (Flow.template_execute_iff (gridCode B order) (some 1) (gridWords B order w)
            src (fun _ => 0) (fun _ => 0) mem gf [] ⟨ge,some row⟩).mp hg
          obtain ⟨R,mR,eR,rval,_,_⟩ := (Flow.template_execute_iff (DemandPreparation.repetitionCall d) (some 2)
            (DemandPreparation.publicWords order p B.scale w) src (fun _ => 0) (fun _ => 0)
            (writeMemory mem dst row) fuel [] ⟨re,some u⟩).mp hr
          rw [← Call.exec_memory eG,hgm] at eG
          rw [← Call.exec_memory eR,hrm] at eR
          exact ⟨G,R,eG,(Option.some.inj gval).symm,eR,(Option.some.inj rval).symm⟩

/-- Assemble the address operands and grid, repetition, and payload constants for the selected
motif template. -/
noncomputable def motifData (order : Fin d ≃ D) (supply : Fin n ≃ S) (w : ℕ)
    (addr : Fin 4 → BurstRAM.Word w) : Fin (motifPass B order n).params → BurstRAM.Word w :=
  words addr (gridWords B order w) (DemandPreparation.publicWords order p B.scale w) (payloadWords B supply w)

/-- Instruction allowance for one fused term call at the given word width and maximum demand
width. -/
noncomputable def budget (d n w M : ℕ) :=
  15 + (6*d+(11*d+4)*B.grid.demands.toList.length+8) +
    (6*d+7*((∑ i, MotifAdmission.weight p i).size+2*Nat.clog 2 (M+1))+10) + PayloadWrite.storedFuel B n w

/-- Every admitted tape returns the successor ordinal and the complete term
record. Conversely, at every sufficient cap, successful native calls consume
exactly the canonical outer-choice tapes. -/
theorem native (order : Fin d ≃ D) (supply : Fin n ≃ S)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∃ K : ℕ, ∀ M w, K+4*Nat.clog 2 (M+1) ≤ w → ∀ (addr : Fin 4 → BurstRAM.Word w)
      (j : BurstRAM.Word w) (mem : Memory w),
      let src := source addr j
      let dst := base addr j
      let demand := DemandPreparation.demandAt order src mem
      src.val+d ≤ 2^w → dst.val+2+n < 2^w → (src.val+d ≤ dst.val ∨ dst.val+2+n ≤ src.val) →
      (∀ e, demand e ≤ M) →
      let T := ((motifPass B order n).table.instantiate w (motifData B order supply w addr)).program
      ∃ (hw : outerCap B demand < 2^w) (row u : BurstRAM.Word w),
        B.grid.demands.toList[row.val]? = some (demandGrid B hp demand).val ∧ u.val = repetitions B demand ∧
        ∀ cap, budget B d n w M ≤ cap →
          (∀ bs, (execute T cap (T.start j) mem bs).isSome ↔
            ∃ v, (outerReader B supply hq demand w hw).read bs = some (v,[])) ∧
          ∀ v, ∃ es, execute T cap (T.start j) mem ((outerReader B supply hq demand w hw).encode v) =
            some ⟨es,some (j+1)⟩ ∧ after mem es = TermRecord.recordMemory mem dst row u supply v.val ∧
            choiceBits es = (outerReader B supply hq demand w hw).encode v ∧
            countProbes es ≤ d+B.grid.demands.toList.length*d+d+n+3 ∧ es.length < budget B d n w M := by
  obtain ⟨kh,headers⟩ := TermRecord.headers_native B order hp
  obtain ⟨kv,payload⟩ := PayloadWrite.stored_outer_paths B supply hq
  refine ⟨max kh kv,fun M w hW addr j mem hsrc hdst hsep hD => ?_⟩
  have hk := le_max_left kh kv
  have hk' := le_max_right kh kv
  let src := source addr j
  let dst := base addr j
  let demand := DemandPreparation.demandAt order src mem
  let gf := 6*d+(11*d+4)*B.grid.demands.toList.length+8
  let rf := 6*d+7*((∑ i, MotifAdmission.weight p i).size+2*Nat.clog 2 (M+1))+10
  obtain ⟨row,u,gs,rs,hrow,hu,hh,hgm,hrm,hgb,hrb,hgp,hrp,hgl,hrl⟩ :=
    headers M w (by omega) src dst mem hsrc (by dsimp only [src,dst] at *; omega) hD
  obtain ⟨G,R,hG,G₁,hR,R₂⟩ := components B order src dst row u mem rf gs rs hh hgm hrm
  let middle := TermRecord.withHeaders mem dst row u
  have payloadAddr : (dst+2).val = dst.val+2 := by
    have hfit : dst.val+2+n < 2^w := hdst
    have two : 2 < 2^w := by omega
    rw [Fin.val_add,show (2 : BurstRAM.Word w).val = 2 from Nat.mod_eq_of_lt two,Nat.mod_eq_of_lt (by omega)]
  have hread : (middle (dst+2-1).val).val = repetitions B demand := by
    rw [show dst+2-1 = dst+1 by ring]
    simp [middle,TermRecord.withHeaders,writeMemory,hu,demand]
  obtain ⟨hw,hs,paths⟩ := payload M demand hD w (by omega) (dst+2) middle
    (by rw [payloadAddr]; change dst.val+2+n < 2^w at hdst; omega) hread
  let pre := headerLog dst row u gs rs
  let T := ((motifPass B order n).table.instantiate w (motifData B order supply w addr)).program
  have hdr (cap bs rep) : execute T cap (T.start j) mem bs = some rep ↔
      ∃ vs V mv, Flow.Exec (payloadWords B supply w) (dst+2) (payloadCode B n) (fun _ => 0) middle vs V mv ∧
        rep = ⟨pre++vs,some (j+1)⟩ ∧ pre.length+vs.length < cap ∧ choiceBits vs = bs := by
    have hr' := hR
    rw [← G₁] at hr'
    have he := execute_iff (payloadCode B n) addr (gridWords B order w) (DemandPreparation.publicWords order p B.scale w)
      (payloadWords B supply w) j mem mem (writeMemory mem dst (G 1)) gs rs G R hG hgb hr' hrb cap bs rep
    dsimp only at he
    rw [G₁,R₂] at he
    exact he
  let pf := PayloadWrite.storedFuel B n w
  let Q := (PayloadWrite.storedMachine B supply w).program
  have part (bs : List Bool) (r : Report w) : execute Q pf (Q.start (dst+2)) middle bs = some r ↔
      ∃ V mv, Flow.Exec (payloadWords B supply w) (dst+2) (payloadCode B n) (fun _ => 0) middle r.events V mv ∧
        r.result = none ∧ r.events.length < pf ∧ choiceBits r.events = bs :=
    Flow.template_execute_iff (payloadCode B n) none (payloadWords B supply w) (dst+2) (fun _ => 0) (fun _ => 0)
      middle pf bs r
  have len : pre.length = 15+gs.length+rs.length := by simp [pre,headerLog]; omega
  have enough (vs : List (Event w)) (hlt : vs.length < pf) : pre.length+vs.length < budget B d n w M := by
    rw [len]
    change gs.length < gf at hgl
    change rs.length < rf at hrl
    change _ < 15+gf+rf+pf
    omega
  refine ⟨hw,row,u,hrow,hu,fun cap hcap => ⟨fun bs => ?_,fun v => ?_⟩⟩
  · rw [← hs bs,Option.isSome_iff_exists,Option.isSome_iff_exists]
    constructor
    · rintro ⟨r,he⟩
      obtain ⟨vs,V,mv,hv,_,_,hb⟩ := (hdr cap bs r).mp he
      exact ⟨⟨vs,none⟩,(part bs _).mpr ⟨V,mv,hv,rfl,PayloadWrite.storedCall_exec_length_lt B hv,hb⟩⟩
    · rintro ⟨r,he⟩
      obtain ⟨V,mv,hv,_,hlt,hb⟩ := (part bs r).mp he
      exact ⟨_,(hdr cap bs _).mpr ⟨r.events,V,mv,hv,rfl,(enough _ hlt).trans_le hcap,hb⟩⟩
  · obtain ⟨vs,run,hm,hp',hv,hb⟩ := paths v
    obtain ⟨V,mv,he,_,_,_⟩ := (part _ _).mp run
    have fits := enough vs hv
    refine ⟨pre++vs,(hdr _ _ _).mpr ⟨vs,V,mv,he,rfl,fits.trans_le hcap,hb⟩,?_,?_,?_,?_⟩
    · have first : after mem pre = middle := by
        simp only [pre,headerLog,after,List.foldl_append]
        change after (writeMemory (after (writeMemory (after mem gs) dst row) rs) (dst+1) u) [] = _
        rw [hgm,hrm]; rfl
      rw [show after mem (pre++vs) = after (after mem pre) vs from List.foldl_append,first]; exact hm
    · simp [pre,headerLog,Flow.choiceBits_append,hgb,hrb,hb,choiceBits,List.replicate_succ]
      rfl
    · simp [pre,headerLog,DemandPreparation.probes_append,hrp,hp',countProbes,List.replicate_succ]
      simp only [Finset.length_toList] at hgp
      omega
    · rwa [List.length_append]

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedTerms
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Grid for the six-vertex shrinking motif, with two demand columns and eight supply columns. -/
def shrinkGrid (B : S.Templates) : Grid k where
  J := Fin 6
  D := Bool
  E := Bool × Fin 4
  src := ShrinkMotif.demandSource
  dst := ShrinkMotif.demandTarget
  graph := ShrinkMotif.supply
  p := ShrinkMotif.demandMass
  q := ShrinkMotif.supplyMass
  comparison := 31/16
  relaxed := shrinkComparison
  block := B.shrink
  pPos := ShrinkMotif.demandMass_pos
  qPos := ShrinkMotif.supplyMass_pos
  demandOrder := ⟨2,finTwoEquiv⟩
  supplyOrder := Order.prod ⟨2,finTwoEquiv⟩ (Order.fin 4)

/-- Grid for a refresh block, with tie demands and supply edges indexed by port and expander
slot. -/
def refreshGrid (B : S.Templates) : Grid k where
  J := Fin (2^S.portExponent)
  D := DegreeRefresh.Tie (2^S.portExponent)
  E := Fin (2^S.portExponent) × Fin (2^S.expanderExponent)
  src := Refresh.tieSource
  dst := Refresh.tieTarget
  graph := S.portSupply
  p := Refresh.tieMass
  q := Refresh.expanderMass S.baseDegree
  comparison := S.portComparison
  relaxed := S.portComparison+1
  block := B.refresh
  pPos _ := zero_lt_one
  qPos _ := by unfold Refresh.expanderMass BlockSchedule.baseDegree; positivity
  demandOrder := ⟨_, (Fintype.equivFin _).symm⟩
  supplyOrder := (Order.fin (2 ^ S.portExponent)).prod (Order.fin (2 ^ S.expanderExponent))

variable {a g b n : ℕ} {X : State a g} {p : StatePass R X b n}

/-- Select the shrinking or refresh grid according to the pass origin. -/
def grid : (o : PassOrigin B f hf p) → Grid k
  | .shrink .. => shrinkGrid B
  | .refresh .. => refreshGrid B

/-- Actual input and selected output rows of the grid, in the same motif order
as the compression pass. -/
structure Batch (G : Grid k) (m M : ℕ) where
  /-- Width requested on each demand edge at each physical motif ordinal. -/
  demand : Fin m → G.D → ℕ
  bound : ∀ i e, demand i e ≤ M
  /-- Selected admissible term for the demand row at each motif ordinal. -/
  choice : TermRecordScan.Choices G.block demand

set_option maxHeartbeats 1800000 in
/-- Arrange the actual pass demands and selected terms in physical motif order. -/
def batch (o : PassOrigin B f hf p) (c : p.step.Choice) :
    Batch (grid o) o.motifCount X.maxWireWidth := by
  cases o with
  | shrink i h X =>
    subst h
    let ids := shrinkMotifOrder X
    refine ⟨fun j ↦ X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth (ids.entries j),
      fun j e ↦ ?_,fun j ↦ c (ids.entries j)⟩
    exact X.packingData.shrinkDemandWidths_le (State.two_le_packingColors _) (Nat.two_pow_pos _)
      X.shrinkNumber X.packingWidth (fun _ ↦ X.width_le_maxWireWidth _) _ e
  | refresh X =>
    let ids := (Order.prod ⟨_,X.baseIndex.symm⟩ ⟨_,(bitWordFinEquiv n).symm⟩)
    refine ⟨fun j ↦ Refresh.blockDemandWidths (Refresh.splitSlots X) (bitWordFinEquiv _)
      (Refresh.splitWidths X) (ids.entries j),fun j e ↦ ?_,fun j ↦ c (ids.entries j)⟩
    change Refresh.internalWidth _ _ (ids.entries j) e ≤ X.maxWireWidth
    unfold Refresh.internalWidth
    split <;> exact X.width_le_maxWireWidth _

namespace Grid

variable (G : Grid k)

/-- Number of demand columns scanned in one motif row. -/
abbrev d := G.demandOrder.length
/-- Number of supply columns written in one motif row. -/
abbrev e := G.supplyOrder.length

end Grid

end CompressorRecords.SelectedTerms

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.bitField_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.pair_length _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

/-- Public address operands describe every ordinal in the supplied layout. -/
def Addresses (L : Layout m d n w) (addr : Fin 4 → BurstRAM.Word w) : Prop :=
  ∀ i, source addr (i.val : BurstRAM.Word w) = L.source i ∧ base addr (i.val : BurstRAM.Word w) = L.base i

/-- Native strided motif program instantiated with the grid, column orders, and four address
operands. -/
noncomputable abbrev program (addr : Fin 4 → BurstRAM.Word w) :=
  ((motifPass B order n).table.instantiate w (motifData B order supply w addr)).program

structure RowEffect (L : Layout m d n w) (demand : Fin m → D → ℕ) (M : ℕ) (i : Fin m)
    (initial : Memory w) (fresh : Report w) (old : List (Report w)) : Prop where
  cursor : fresh.result = some ((i.val+1 : ℕ) : BurstRAM.Word w)
  memory : after initial fresh.events = after initial (eventLog old)
  inputs : Inputs order L demand (after initial fresh.events)
  frame : ∀ x, L.Outside i x → after initial fresh.events x = initial x
  probes : fresh.probes ≤ probesPerRow B d n
  steps : fresh.events.length < budget B d n w M

def Ready (L : Layout m d n w) (addr : Fin 4 → BurstRAM.Word w) (demand : Fin m → D → ℕ) (M cap : ℕ) :=
  ∀ mem, Inputs order L demand mem → ∀ (i : Fin m) (bits : List Bool),
    let T := program B order supply addr
    Option.Rel (RowEffect B order L demand M i mem)
      (execute T cap (T.start (i.val : BurstRAM.Word w)) mem bits)
      (TermRecord.run B order supply (L.source i) (L.base i) mem (prepFuel (p := p) d M) bits)

theorem row_ready (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∃ K : ℕ, ∀ m M w, K+4*Nat.clog 2 (M+1) ≤ w → ∀ (L : Layout m d n w) addr,
      Addresses L addr → ∀ (demand : Fin m → D → ℕ), (∀ i e, demand i e ≤ M) →
      ∀ cap, budget B d n w M ≤ cap → Ready B order supply L addr demand M cap := by
  obtain ⟨kn,native⟩ := native B order supply hp hq
  obtain ⟨ko,original⟩ := TermRecord.run_spec B order supply hp hq
  refine ⟨max kn ko,fun m M w hW L addr haddr demand hD cap hcap mem hin i bits => ?_⟩
  let j : BurstRAM.Word w := i.val
  have hkn := le_max_left kn ko
  have hko := le_max_right kn ko
  have hn := native M w (by omega) addr j mem
  dsimp only at hn
  rw [(haddr i).1,(haddr i).2] at hn
  obtain ⟨hw,row,u,hrow,hu,hf⟩ := hn (L.sourceFits i) (L.termFits i) (L.separate i i) ((hin i) ▸ hD i)
  obtain ⟨hw',row',u',hrow',hu',ha,complete⟩ :=
    original M w (by omega) (L.source i) (L.base i) mem (L.sourceFits i) (L.termFits i)
      (L.separate i i) ((hin i) ▸ hD i)
  obtain ⟨hnative,selected⟩ := hf cap hcap
  have hroweq : row = row' := Fin.ext (row_unique (Finset.nodup_toList _) hrow hrow')
  have hueq : u = u' := Fin.ext (hu.trans hu'.symm)
  subst row' u'
  let T := program B order supply addr
  let old := TermRecord.run B order supply (L.source i) (L.base i) mem (prepFuel (p := p) d M)
  change Option.Rel _ (execute T cap (T.start j) mem bits) (old bits)
  cases hs : execute T cap (T.start j) mem bits with
  | none =>
    have ho : old bits = none := by
      apply Option.not_isSome_iff_eq_none.mp
      intro hsome
      have h := (hnative bits).mpr ((ha bits).mp hsome)
      change (execute T cap (T.start j) mem bits).isSome at h
      simp [hs] at h
    rw [ho]; exact .none
  | some fresh =>
    obtain ⟨v,read⟩ := (hnative bits).mp (by change (execute T cap (T.start j) mem bits).isSome; simp [hs])
    have hbs : bits = (outerReader B supply hq _ w hw).encode v := by
      simpa only [List.append_nil] using (ChoiceReader.read_iff ..).mp read
    obtain ⟨es,he,hm,_,hprobe,hlen⟩ := selected v
    rw [← hbs] at he
    change execute T cap (T.start j) mem bits = some _ at he
    rw [hs] at he
    cases Option.some.inj he
    obtain ⟨rs,ho,_,hmem,_,_,_⟩ := complete v
    rw [← hbs] at ho
    change old bits = some rs at ho
    rw [ho]
    have frame : ∀ x, L.Outside i x → after mem es x = mem x := by
      intro x hx
      rw [hm]
      exact (TermRecord.recordMemory_fields mem (L.base i) row u supply v.val (L.termFits i)).2.2.2 x hx
    exact .some ⟨by simp [j],hm.trans hmem.symm,inputs_after order L hin i frame,frame,hprobe,hlen⟩

structure PassEffect (start M : ℕ) (ids : List (Fin m)) (initial : Memory w)
    (fresh old : List (Report w)) : Prop where
  memory : after initial (eventLog fresh) = after initial (eventLog old)
  cursor : endState (some (start : BurstRAM.Word w)) fresh = some ((start+ids.length : ℕ) : BurstRAM.Word w)
  length : fresh.length = ids.length
  probes : countProbes (eventLog fresh) ≤ ids.length * probesPerRow B d n
  steps : (eventLog fresh).length ≤ ids.length * budget B d n w M
  sites : ∀ r ∈ fresh, r.events.length < budget B d n w M

theorem paired {L : Layout m d n w} {addr : Fin 4 → BurstRAM.Word w} {demand : Fin m → D → ℕ}
    {M cap : ℕ} (ready : Ready B order supply L addr demand M cap) (tapes : Fin m → List Bool)
    (ids : List (Fin m)) (start : ℕ) (sorted : ids.map Fin.val = List.range' start ids.length)
    (mem : Memory w) (hin : Inputs order L demand mem) :
    Option.Rel (PassEffect (d := d) (n := n) B start M ids mem)
      (runSegment (program B order supply addr) cap (some (start : BurstRAM.Word w)) mem (ids.map tapes))
      (walk B order supply L (prepFuel (p := p) d M) tapes ids mem) := by
  induction ids generalizing start mem with
  | nil =>
    exact .some ⟨rfl,rfl,rfl,by simp [eventLog,countProbes],by simp [eventLog],by simp⟩
  | cons i ids ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at sorted
    obtain ⟨rfl,htail⟩ := sorted
    let T := program B order supply addr
    let old := TermRecord.run B order supply (L.source i) (L.base i) mem (prepFuel (p := p) d M) (tapes i)
    let fresh := execute T cap (T.start (i.val : BurstRAM.Word w)) mem (tapes i)
    have both : Option.Rel _ fresh old := ready mem hin i (tapes i)
    cases hf : fresh with
    | none =>
      cases ho : old with
      | none =>
        change Option.Rel _ (match fresh with | none => none | some _ => _) (old.bind _)
        rw [hf,ho]; exact .none
      | some o => rw [hf,ho] at both; cases both
    | some f =>
      cases ho : old with
      | none => rw [hf,ho] at both; cases both
      | some o =>
        rw [hf,ho] at both
        cases both with | some effect =>
        let next := after mem f.events
        have tails := ih (i.val+1) htail next effect.inputs
        simp only [List.map_cons,runSegment,walk,bind]
        change Option.Rel _ (match fresh with | none => none | some f => _) (old.bind _)
        rw [hf,ho]
        simp only [Option.bind_some,effect.cursor,← effect.memory]
        cases ht : runSegment T cap (some ((i.val+1 : ℕ) : BurstRAM.Word w)) next (ids.map tapes) with
        | none =>
          cases hto : walk B order supply L (prepFuel (p := p) d M) tapes ids next with
          | none => exact .none
          | some _ => rw [ht,hto] at tails; cases tails
        | some fs =>
          cases hto : walk B order supply L (prepFuel (p := p) d M) tapes ids next with
          | none => rw [ht,hto] at tails; cases tails
          | some os =>
            rw [ht,hto] at tails
            cases tails with | some effects =>
            refine .some ⟨?_,?_,?_,?_,?_,?_⟩
            · change after mem (f.events++eventLog fs) = after mem (eventLog (o++os))
              rw [show after mem (f.events++eventLog fs) = after next (eventLog fs) from List.foldl_append]
              rw [effects.memory,show eventLog (o++os) = eventLog o ++ eventLog os from List.flatMap_append,
                show after mem (eventLog o ++ eventLog os) = after (after mem (eventLog o)) (eventLog os) from List.foldl_append,
                ← effect.memory]
            · change endState f.result fs = _
              rw [effect.cursor,effects.cursor]
              simp [Nat.add_assoc,Nat.add_comm 1]
            · simp [effects.length]
            · change countProbes (f.events++eventLog fs) ≤ (ids.length+1)*probesPerRow B d n
              rw [DemandPreparation.probes_append,Nat.succ_mul]
              have h := effect.probes
              change countProbes f.events ≤ _ at h
              exact (Nat.add_le_add h effects.probes).trans_eq (Nat.add_comm ..)
            · change (f.events++eventLog fs).length ≤ (ids.length+1)*budget B d n w M
              rw [List.length_append,Nat.succ_mul]
              exact (Nat.add_le_add effect.steps.le effects.steps).trans_eq (Nat.add_comm ..)
            · intro r hr
              rcases List.mem_cons.mp hr with rfl | h
              · exact effect.steps
              · exact effects.sites r h

/-- One fixed native table traverses the complete layout. Each vector family
determines one successful tape tuple, and all stored row headers and supply
fields survive in the final memory. -/
theorem scan_native (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∃ K : ℕ, ∀ m M w, K+4*Nat.clog 2 (M+1) ≤ w → ∀ (L : Layout m d n w) addr,
      Addresses L addr → ∀ (demand : Fin m → D → ℕ), (∀ i e, demand i e ≤ M) →
      ∀ (mem : Memory w), Inputs order L demand mem → ∀ cap, budget B d n w M ≤ cap →
      let T := program B order supply addr
      let run := fun tapes : Fin m → List Bool => runSegment T cap (some 0) mem (List.ofFn tapes)
      (∀ tapes, (run tapes).isSome ↔ ∃! v : Choices B demand,
        tapes = fun i => tape B supply (demand i) w (v i).val) ∧
      ∀ v : Choices B demand, ∃ rs, run (fun i => tape B supply (demand i) w (v i).val) = some rs ∧
        (∀ i, Fields B supply hp (demand i) (v i).val (L.base i) (after mem (eventLog rs))) ∧
        (∀ x, (∀ i, L.Outside i x) → after mem (eventLog rs) x = mem x) ∧
        endState (some (0 : BurstRAM.Word w)) rs = some (m : BurstRAM.Word w) ∧
        rs.length = m ∧ branchPaths rs = List.ofFn (fun i => tape B supply (demand i) w (v i).val) ∧
        countProbes (eventLog rs) ≤ m*probesPerRow B d n ∧ (eventLog rs).length ≤ m*budget B d n w M := by
  obtain ⟨kw,workers⟩ := row_ready B order supply hp hq
  obtain ⟨kr,records⟩ := TermRecordScan.run_spec B order supply hp hq
  refine ⟨max kw kr,fun m M w hW L addr addrs demand hD mem hin cap hcap => ?_⟩
  have hkw := le_max_left kw kr
  have hkr := le_max_right kw kr
  have ready := workers m M w (by omega) L addr addrs demand hD cap hcap
  obtain ⟨legal,full⟩ := records m M w (by omega) L demand hD mem hin
  let ids := List.finRange m
  let run := fun tapes : Fin m → List Bool => runSegment (program B order supply addr) cap (some 0) mem (List.ofFn tapes)
  have sync (tapes : Fin m → List Bool) :
      Option.Rel (PassEffect (d := d) (n := n) B 0 M ids mem) (run tapes)
        (walk B order supply L (prepFuel (p := p) d M) tapes ids mem) := by
    simpa only [run,ids,List.ofFn_eq_map,Nat.cast_zero] using paired B order supply ready tapes ids 0 (ordinal_order m) mem hin
  refine ⟨fun tapes => (isSome_iff_of_rel (sync tapes)).trans (legal tapes),fun v => ?_⟩
  let bs := fun i => tape B supply (demand i) w (v i).val
  obtain ⟨old,ho,fields,frame,_⟩ := full v
  change walk B order supply L (prepFuel (p := p) d M) bs ids mem = some old at ho
  have he := sync bs
  rw [ho] at he
  cases hf : run bs with
  | none => rw [hf] at he; cases he
  | some fresh =>
    rw [hf] at he
    cases he with | some effect =>
    have branches := ((runSegment_iff ..).mp hf).2.2
    refine ⟨fresh,hf,?_,?_,?_,?_,branches,?_,?_⟩
    · rw [effect.memory]; exact fields
    · rw [effect.memory]; exact frame
    · simpa only [ids,List.length_finRange,Nat.zero_add,Nat.cast_zero] using effect.cursor
    · simpa only [ids,List.length_finRange] using effect.length
    · simpa only [ids,List.length_finRange] using effect.probes
    · simpa only [ids,List.length_finRange] using effect.steps

end CompressorRecords.TermWorker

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

/-- The readback required at the completion of one native substep.
Its DFS prefix is advanced by the size of this input state; both words
written to the successor belong to the next pass's input header. -/
structure Emission (L : Layout) (i : ℕ) (v : SelectedLevel B f hf) (m out : Memory w) where
  /-- Placement directory published by the selected pass in its output memory, bounded by the
  next level's start. -/
  dir : LevelDirectory v out (levelStart L (i+1))
  lower : levelsBase L ≤ (dir.pub 1).val
  keepBase : out (levelStart L i+14) = m (levelStart L i+14)
  keepRole : out (levelStart L i+27) = m (levelStart L i+27)
  nextBase : out (levelStart L (i+1)+14) =
    m (levelStart L i+14) + ((B.recordLimit+2 : ℕ) : Word w)*(v.input.positions : Word w)
  nextRole : out (levelStart L (i+1)+27) = ((BlockMetadata.producingRole v.origin).code : Word w)
  old : out (levelStart L i+21) = dir.pub 0
  directory : out (levelStart L i+22) = dir.pub 2 ∧ out (levelStart L i+24) = dir.pub 3 ∧
    out (levelStart L i+25) = dir.pub 5 ∧ out (levelStart L i+26) = dir.pub 4

open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

end CompressorRecords.SelectedDirectoryHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedDirectoryEmission
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native metadata publications for selected directory histories

The preimage worker supplies the arrays in the incoming memory. The
metadata worker leaves these arrays intact and installs the five directory
operands and the next state's DFS header. Later term-head publishers can
extend the emission by preserving precisely those cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedDirectoryHistory

open BurstRAM Compression DescriptorSpace PairSimulation.TraversalRows
open BlockPlanner PhaseRecipe Schedule
open scoped Fin.CommRing

variable {w : ℕ} {k A : Type*} [_root_.Field k] [CommRing A] {S : BlockSchedule k}
variable {B : S.Templates} {f : B.Entry → A} {hf : B.IsSolution f} {v : SelectedLevel B f hf}
variable {L : Layout} {i : ℕ} {m m₀ out out' : Memory w}

/-- The five packet fields read by the traversal controller, in the
metadata writer's twelve-word order. -/
def PlacementWords (values : Fin 12 → Word w) (pub : Fin 6 → Word w) : Prop :=
  values 6 = pub 0 ∧ values 7 = pub 2 ∧ values 9 = pub 3 ∧ values 10 = pub 5 ∧ values 11 = pub 4

/-- Recover the pre-pass input after preliminary work on placement and incidence
arrays which leaves the DFS base and role of the active state intact. -/
noncomputable def Emission.prepend (e : Emission L i v m out)
    (base : m (levelStart L i+14) = m₀ (levelStart L i+14))
    (role : m (levelStart L i+27) = m₀ (levelStart L i+27)) : Emission L i v m₀ out :=
  { e with
    keepBase := e.keepBase.trans base
    keepRole := e.keepRole.trans role
    nextBase := by rw [e.nextBase,base] }

/-- Term pointers and scheduler writes can follow the packet in the same
pass. They only need to frame its placement arrays and these header offsets. -/
noncomputable def Emission.transfer (e : Emission L i v m out)
    (arrays : SourceTransport.Agree (Directory.cells e.dir.pub) out out')
    (active : ∀ o ∈ [14,21,22,24,25,26,27], out' (levelStart L i+o) = out (levelStart L i+o))
    (successor : ∀ o ∈ [14,27], out' (levelStart L (i+1)+o) = out (levelStart L (i+1)+o)) :
    Emission L i v m out' := by
  exact ⟨e.dir.transport arrays,e.lower,(active 14 (by decide)).trans e.keepBase,
    (active 27 (by decide)).trans e.keepRole,(successor 14 (by decide)).trans e.nextBase,
    (successor 27 (by decide)).trans e.nextRole,(active 21 (by decide)).trans e.old,
    (active 22 (by decide)).trans e.directory.1,(active 24 (by decide)).trans e.directory.2.1,
    (active 25 (by decide)).trans e.directory.2.2.1,(active 26 (by decide)).trans e.directory.2.2.2⟩

@[simp] theorem Emission.prepend_pub (e : Emission L i v m out) (base role) :
    (e.prepend (m₀ := m₀) base role).dir.pub = e.dir.pub := rfl

@[simp] theorem Emission.transfer_pub (e : Emission L i v m out) (arrays active successor) :
    (e.transfer (out' := out') arrays active successor).dir.pub = e.dir.pub := rfl

variable {workspace : Word w} {positions blocks t step : ℕ} {fields : BlockMetadata.Fields}
variable {rs : List (Report w)}
local notation "plan" => BlockProgram.script B
local notation "layout" => BlockProgram.layout B workspace.val positions blocks
local notation "first" => Script.levelsPerBlock plan*t
local notation "cur" => first+step
local notation "head" => levelStart layout cur
local notation "next" => levelStart layout (cur+1)

/-- Construct the pass emission from the actual three metadata visits and
the completed native preimage rows. The owner column starts past the scalar
packet, and the entire directory ends before the successor header. -/
noncomputable def Emission.ofPublished
    (p : BlockMetadata.Published B workspace positions blocks t step (BlockMetadata.producingRole v.origin)
      fields m v.input.positions rs)
    (d : LevelDirectory v m next) (lower : head+28 ≤ (d.pub 1).val)
    (values : PlacementWords (fun j => after m (eventLog rs) (head+15+j.val)) d.pub) :
    Emission layout cur v m (after m (eventLog rs)) := by
  have stepEq : first+(step+1) = cur+1 := Nat.add_assoc .. |>.symm
  have wide : 28 ≤ levelWords layout := by
    change 28 ≤ 54+6+6+6*slotCapacity layout+6*tableWords layout
    omega
  have span : head+28 ≤ next := by
    have advance (j : ℕ) : levelStart layout (j+1) = levelStart layout j+levelWords layout := by
      simp only [levelStart,Nat.succ_mul,Nat.add_assoc]
    rw [advance]
    exact Nat.add_le_add_left wide head
  have arrays : SourceTransport.Agree (Directory.cells d.pub) m (after m (eventLog rs)) := by
    intro x hx
    obtain ⟨lo,hi⟩ := Directory.cells_interval d hx
    exact (p.outside x (by omega) (by rw [stepEq]; omega) (by rw [stepEq]; omega)).symm
  have keep (o : ℕ) (ho : o = 14 ∨ o = 27) : after m (eventLog rs) (head+o) = m (head+o) := by
    apply p.outside <;> first | omega | rw [stepEq]; omega
  have low : levelsBase layout ≤ head := Nat.le_add_right ..
  exact ⟨d.transport arrays,show levelsBase layout ≤ (d.pub 1).val by omega,keep 14 (Or.inl rfl),keep 27 (Or.inr rfl),
    stepEq ▸ p.successor,stepEq ▸ p.tag,values.1,values.2.1,values.2.2.1,values.2.2.2.1,values.2.2.2.2⟩

@[simp] theorem Emission.ofPublished_pub
    (p : BlockMetadata.Published B workspace positions blocks t step (BlockMetadata.producingRole v.origin)
      fields m v.input.positions rs)
    (d : LevelDirectory v m next) (lower values) :
    (Emission.ofPublished p d lower values).dir.pub = d.pub := rfl

end CompressorRecords.SelectedDirectoryHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationSelectorReindex
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Full-word native term tapes and compact semantic selectors

The native ordinal worker guesses each nontrivial coordinate in a machine
word. The local-history reader uses the cap of its current level. Both
choices decode to the same admitted profile at the same physical ordinal.
The resulting equivalence acts only on term selections and preserves each
selected continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms NetworkKernel BurstRAM BurstRAM.PrivateRAM
open scoped Classical Fin.CommRing

variable {k : Type*} [Field k] {S : BlockSchedule k} {B : S.Templates} {A : Type*} [CommRing A]
  {f : B.Entry → A} {hf : B.IsSolution f}
variable {a g b n : ℕ} {X : State a g} {p : StatePass A X b n}

/-- The selected term before reading any bits, in physical motif ordinal order. -/
structure TermRows (G : Grid k) (m M : ℕ) (C : Type) where
  /-- The input demand width for each demand edge of each motif, indexed by physical motif
  ordinal. -/
  demand : Fin m → G.D → ℕ
  bounded : ∀ i e, demand i e ≤ M
  /-- Bijection between a pass term choice and the family of admitted supply profiles for its
  motifs' demand rows. -/
  rows : C ≃ TermRecordScan.Choices G.block demand

set_option maxHeartbeats 1500000 in
/-- Arrange the shrink or refresh motifs in physical ordinal order, with their demand widths
and the corresponding bijection from pass choices to admitted supply profiles. -/
noncomputable def termRows (o : PassOrigin B f hf p) :
    TermRows (grid o) o.motifCount X.maxWireWidth p.step.Choice := by
  cases o with
  | shrink i h X =>
    subst h
    let ids := shrinkMotifOrder X
    let d := X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth
    refine ⟨fun j => d (ids.entries j), fun j e => ?_, (Equiv.piCongrLeft (fun u => ↥(MotifConversion.outerIndices B.shrink (d u))) ids.entries).symm⟩
    exact X.packingData.shrinkDemandWidths_le (State.two_le_packingColors _) (Nat.two_pow_pos _)
      X.shrinkNumber X.packingWidth (fun _ => X.width_le_maxWireWidth _) _ e
  | refresh X =>
    let ids := (Order.prod ⟨_, X.baseIndex.symm⟩ ⟨_, (bitWordFinEquiv n).symm⟩)
    let d := Refresh.blockDemandWidths (Refresh.splitSlots X) (bitWordFinEquiv _) (Refresh.splitWidths X)
    refine ⟨fun j => d (ids.entries j), fun j e => ?_, (Equiv.piCongrLeft (fun u => ↥(MotifConversion.outerIndices B.refresh (d u))) ids.entries).symm⟩
    change Refresh.internalWidth _ _ _ _ ≤ _
    unfold Refresh.internalWidth
    split <;> exact X.width_le_maxWireWidth _

/-- The rows used to decode native tapes are the actual demand and supply
coordinates stored by the existing selected term batch. -/
theorem termRows_batch (o : PassOrigin B f hf p) (c : p.step.Choice) :
    (termRows o).demand = (batch o c).demand ∧ ∀ j, ((termRows o).rows c j).val = ((batch o c).choice j).val := by
  cases o with
  | shrink i h X => subst h; exact ⟨rfl,fun _ => rfl⟩
  | refresh X => exact ⟨rfl,fun _ => rfl⟩

/-- The grid-dependent additive word-width constant in the native term scan's bound, before the
logarithmic contribution from the maximum demand width. -/
noncomputable def workerFit (G : Grid k) := (TermWorker.scan_native G.block G.demandOrder.entries
  G.supplyOrder.entries G.pPos G.qPos).choose

/-- Public addressing, input rows, and the integer and instruction bounds
for the fixed ordinal worker on one actual pass. -/
structure WorkerInput (o : PassOrigin B f hf p) (w : ℕ) where
  /-- Addresses and separation bounds for the demand and output term rows of every motif in
  this pass. -/
  layout : TermRecordScan.Layout o.motifCount (grid o).d (grid o).e w
  /-- The worker's four address words in order, giving the demand base, demand stride, term
  base, and term stride. -/
  addr : Fin 4 → Word w
  addresses : TermWorker.Addresses layout addr
  /-- The initial worker memory containing the pass's demand widths at their assigned
  addresses. -/
  memory : Memory w
  inputs : TermRecordScan.Inputs (grid o).demandOrder.entries layout (termRows o).demand memory
  width : workerFit (grid o) + 4 * Nat.clog 2 (X.maxWireWidth+1) ≤ w
  /-- Instruction allowance for each native motif call, large enough for the worker at this
  word width and maximum wire width. -/
  fuel : ℕ
  clock : TermWorker.budget (grid o).block (grid o).d (grid o).e w X.maxWireWidth ≤ fuel

variable {o : PassOrigin B f hf p} {w : ℕ}

/-- Run one term-worker call per motif in ordinal order, starting with cursor zero and the
supplied memory. Successful execution returns the reports for all calls. -/
noncomputable def WorkerInput.run (I : WorkerInput o w) (tapes : Fin o.motifCount → List Bool) :=
  let G := grid o
  runSegment (TermWorker.program G.block G.demandOrder.entries G.supplyOrder.entries I.addr)
    I.fuel (some 0) I.memory (List.ofFn tapes)

/-- Families of per-motif burst tapes for which the native term-worker scan succeeds on this
input. -/
abbrev WorkerInput.Accepted (I : WorkerInput o w) := {tapes : Fin o.motifCount → List Bool // (I.run tapes).isSome}

/-- Encode the selected supply profile at one physical motif ordinal as its native burst tape,
in the grid's supply order and at the worker's coordinate width. -/
noncomputable def workerTapes (o : PassOrigin B f hf p) (w : ℕ) (v : p.step.Choice) (j : Fin o.motifCount) :=
  let G := grid o
  TermRecordScan.tape G.block G.supplyOrder.entries ((termRows o).demand j) w (((termRows o).rows v j).val)

/-- One accepting full-width stream family for every actual term, with
the payload words in their prescribed strided rows. -/
noncomputable def WorkerInput.termEquiv (I : WorkerInput o w) : p.step.Choice ≃ I.Accepted := by
  let G := grid o
  let D := termRows o
  have h := (TermWorker.scan_native G.block G.demandOrder.entries G.supplyOrder.entries G.pPos G.qPos).choose_spec
    o.motifCount X.maxWireWidth w I.width I.layout I.addr I.addresses D.demand D.bounded I.memory I.inputs I.fuel I.clock
  have sound := h.1
  have total := h.2
  let encode (v : p.step.Choice) : I.Accepted := ⟨workerTapes o w v, by
    obtain ⟨rs,hr,_⟩ := total (D.rows v)
    exact Option.isSome_iff_exists.mpr ⟨rs,hr⟩⟩
  apply Equiv.ofBijective encode
  constructor
  · intro v u heq
    have eq := congrArg Subtype.val heq
    obtain ⟨v', hv', hu⟩ := (sound _).mp (encode v).prop
    apply D.rows.injective
    exact (hu (D.rows v) rfl).trans (hu (D.rows u) eq).symm
  · intro tapes
    obtain ⟨v,hv,_⟩ := (sound tapes.val).mp tapes.prop
    refine ⟨D.rows.symm v, Subtype.ext ?_⟩
    change (fun j => TermRecordScan.tape G.block G.supplyOrder.entries (D.demand j) w ((D.rows (D.rows.symm v) j).val)) = tapes.val
    rw [Equiv.apply_symm_apply]
    exact hv.symm

/-- The concrete native pass updates the physical term rows and returns
exactly the re-encoded choice tapes, one burst per motif ordinal. -/
theorem WorkerInput.selected_run (I : WorkerInput o w) (v : p.step.Choice) :
    let G := grid o
    ∃ rs, I.run (I.termEquiv v).val = some rs ∧
      (∀ j, TermRecordScan.Fields G.block G.supplyOrder.entries G.pPos ((batch o v).demand j)
        ((batch o v).choice j).val (I.layout.base j) (after I.memory (eventLog rs))) ∧
      branchPaths rs = List.ofFn (workerTapes o w v) := by
  let G := grid o
  let D := termRows o
  have h := (TermWorker.scan_native G.block G.demandOrder.entries G.supplyOrder.entries G.pPos G.qPos).choose_spec
    o.motifCount X.maxWireWidth w I.width I.layout I.addr I.addresses D.demand D.bounded I.memory I.inputs I.fuel I.clock
  obtain ⟨rs,hr,hfield,_,_,_,hbits,_⟩ := h.2 (D.rows v)
  exact ⟨rs,hr,fun j => by simpa only [← (termRows_batch o v).1, ← (termRows_batch o v).2 j] using hfield j,hbits⟩


end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationSelectorRow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Bundle the control type with its physical machine table, so equality
of installed tables can be used even when the catalog indexes differ. -/
abbrev ProgramTable (w : ℕ) := (Q : Type) × BurstRAM.Program w Q

/-- The term-worker program paired with its control type, instantiated from the pass grid, the
demand and supply orders, and the input's four address words. -/
noncomputable def WorkerInput.table (I : WorkerInput o w) : ProgramTable w :=
  ⟨_,TermWorker.program (grid o).block (grid o).demandOrder.entries (grid o).supplyOrder.entries I.addr⟩

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationWorkerCut
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The native term-worker cut at a physical calendar boundary

Build every branch's source row from its encoded tapes and the actual
reports returned by the term worker. The same boundary certificate
recovers arbitrary accepting streams. The successor memory contains the
records written by the recovered term.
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
  {a g b n w : ℕ} {X : State a g} {p : StatePass A X b n} {o : PassOrigin B f hf p}
  {d initial phases cap : ℕ} {C : Catalog d} {plan : Config C initial phases} {ports : Ports w} {m : Memory w}

/-- Instantiate the catalog worker named at the current calendar row with the directory words
computed from that row's phase and memory. -/
def RowStartTable (entry : Run.RowStart plan ports cap m) : ProgramTable w :=
  let x := rowInput plan ports m entry.phase
  ⟨_,((C entry.worker).table.instantiate w (Directory.words C ports entry.worker x)).program⟩

/-- Calendar step for a semantic term choice, recording the entry phase, worker and fuel
together with the per-motif worker tapes and reports from the selected run. -/
noncomputable def WorkerInput.selectedStep (I : WorkerInput o w) (entry : Run.RowStart plan ports cap m)
    (i : p.step.Choice) : Run.Step d (initial+phases) w :=
  ⟨entry.phase,⟨rowInput plan ports m entry.phase,entry.worker,entry.fuel,List.ofFn (workerTapes o w i),(I.selected_run i).choose⟩⟩

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end


