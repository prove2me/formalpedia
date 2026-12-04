-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run.preparation_footprints
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:33:54.368364+00:00
-- url     : https://prove2.me/submissions/2ac4f3ce-5afa-4265-ab31-137dd035fdde

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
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
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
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
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_b3.hex_e4.Def_OAIQ684E035
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016
import Theorems.hex_30.hex_e2.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkInput_Run_classify_access
import Theorems.hex_96.hex_af.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkInput_Run_placement_access
import Theorems.hex_14.hex_85.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkRAM_visit_native

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

variable {w : ℕ}

theorem collectPreimage_trace (pub : Fin 6 → Word w) (i : Word w) (regs : Regs w 7)
    (mem : Memory w) (hi : i < pub 0) (ho : ownerAt pub mem i < pub 2)
    (hcap : mem (countAt pub (ownerAt pub mem i)).val < pub 4) :
    ∃ rs, trace pub i collectPreimage regs mem =
      some (collectEvents pub mem i, rs, collectUpdate pub mem i) ∧ rs 3 = i + 1 := by
  unfold ownerAt countAt at *
  simp (config := { decide := true }) [collectPreimage, prepareRow, appendRecord, trace,
    Op.effect, BinaryOp.eval, Function.update, hi, ho, hcap, collectEvents, collectUpdate,
    ownerAt, countAt, rowAt]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem collectPreimage_invalid (pub : Fin 6 → Word w) (i : Word w) (regs : Regs w 7)
    (mem : Memory w) (h : ¬(i < pub 0 ∧ ownerAt pub mem i < pub 2 ∧
      mem (countAt pub (ownerAt pub mem i)).val < pub 4)) :
    trace pub i collectPreimage regs mem = none := by
  unfold ownerAt countAt at h
  by_cases hi : i < pub 0 <;>
    by_cases ho : mem (pub 1 + i).val < pub 2 <;>
    simp (config := { decide := true }) [collectPreimage, prepareRow, appendRecord, trace,
      Op.effect, BinaryOp.eval, Function.update, hi, ho] at h ⊢
  simp [not_lt_of_ge h]

/-- A scan visit through the fixed native table, starting with zeroed private state. -/
theorem collectPreimage_native (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w)
    (hi : i < pub 0) (ho : ownerAt pub mem i < pub 2)
    (hcap : mem (countAt pub (ownerAt pub mem i)).val < pub 4) :
    let M := (template collectPreimage 3).instantiate w pub
    execute M.program 23 (M.program.start i) mem [] =
      some ⟨collectEvents pub mem i, some (i + 1)⟩ := by
  obtain ⟨rs, ht, hrs⟩ := collectPreimage_trace pub i (fun _ => 0) mem hi ho hcap
  let M := (template collectPreimage 3).instantiate w pub
  change execute M.program (1 + collectPreimage.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hrs]

end CompressorRecords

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

/-- In each bundle, the thick-wire row and the motif row account for every
color-mask and slot-label combination exactly once. -/
theorem bundle_row_lengths_add {d c : ℕ} (hc : 2 ≤ c) :
    2 ^ c * d / 4 + PackingData.pieceCount d c = 2 ^ c * d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h : 2 ^ (2 + k) * d = 4 * (2 ^ k * d) := by rw [pow_add]; ring
  simp only [PackingData.pieceCount, h]
  omega

/-- Both gather scans together read exactly the old physical arc count. -/
theorem bundle_rows_total (n a g : ℕ) :
    numBundles n a g * (2 ^ Shrink.colors a * 2 ^ a / 4) +
        numBundles n a g * PackingData.pieceCount (2 ^ a) (Shrink.colors a) =
      (n * 2 ^ (packingLaneBits a g)) * 2 ^ a := by
  have hc : 2 ≤ Shrink.colors a := by
    have hp := Nat.two_pow_pos a
    unfold Shrink.colors
    omega
  rw [← Nat.mul_add, bundle_row_lengths_add hc]
  simp only [numBundles, packingLaneBits, Shrink.J, Shrink.colors, pow_add]
  ring

end CompressorRecords.BundleKeys

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleFixedGather
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed-bank worker for gathering the complete pair of bundle key tables

The cursor visits a packed port's thick-wire entries followed by its motif
entries. The physical rectangular arrays keep all thick rows first and all
motif rows second. Integer division and a single bit computed from the
within-port position give the correct physical row without changing the
public parameter bank between calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open ShrinkRAM (div mod)

variable {w : ℕ}

theorem native (p : Fin 7 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 29 (M.program.start i) m [] = some ⟨events p m i,some (i+1)⟩ := by
  change execute ((template visit 0).instantiate w p).program (1+visit.length) ⟨_,i,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template,run_eq_trace]
  rfl

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleGatherCoordinates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense cursor order and physical addresses for the fixed-bank key gather

Each cursor decodes to a packed port and an element of the disjoint sum of
its thick and motif entries. The physical address embeds this sum into two
separate sets of equal-stride rows. Both maps work with empty classes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BundleKeys
open ShrinkRAM (div mod)
open scoped Fin.CommRing

variable {w : ℕ} (t : KeyTable w)

private theorem word_add (a b : ℕ) : word (w := w) a + word b = word (a+b) :=
  Fin.ext (Nat.add_mod ..).symm

private theorem word_mul (a b : ℕ) : word (w := w) a * word b = word (a*b) :=
  Fin.ext (Nat.mul_mod ..).symm

private theorem div_val (a b : Word w) : (div a b).val = a.val/b.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt a.isLt)

private theorem mod_val (a b : Word w) : (mod a b).val = a.val%b.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt a.isLt)

private theorem word_ext {i : Word w} {k : ℕ} (h : i.val = k) : i = word k := by
  subst k; exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm

private theorem mark (z k : Word w) (hz : z.val+1 < 2^w) :
    let q := div k (z+1)
    1-div q q = if z.val < k.val then 0 else 1 := by
  intro q
  have hs : (z+1).val = z.val+1 := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < 2^w by omega),Nat.mod_eq_of_lt hz]
  have hq : q.val = k.val/(z.val+1) := (div_val _ _).trans (by rw [hs])
  by_cases h : z.val < k.val
  · have hp := Nat.div_pos (Nat.succ_le_of_lt h) (Nat.zero_lt_succ z.val)
    have he : div q q = 1 := by
      apply Fin.ext
      rw [div_val,Nat.div_self (hq ▸ hp),Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp [he,h]
  · have he : q.val = 0 := hq.trans (Nat.div_eq_of_lt (by omega))
    have eqn : div q q = 0 := Fin.ext (by rw [div_val,he,Nat.div_zero,Fin.val_zero])
    simp [eqn,h]

/-- The native decoder gives the exact embedded slot. The stop word of the
absolute-port scan represents its full entry count. -/
theorem offset_eq (reg : t.Layout) (hsize : entryCount t < 2^w) (j : Fin (entryCount t)) :
    (offset (parameters t) (word j.val)).val = (slot t reg j).val := by
  obtain ⟨z,rfl⟩ := (entryIndex t).surjective j
  let b := z.1
  let u := finSumFinEquiv z.2
  let m := t.thickCount+t.motifCount
  let i := word (w := w) (entryIndex t z).val
  have hb : 0 < t.bundles := b.isLt.pos
  have hm : 0 < m := u.isLt.pos
  have hmf : m < 2^w := (Nat.le_mul_of_pos_left m hb).trans_lt hsize
  have hcf : t.thickCount < 2^w := (Nat.le_add_right ..).trans_lt hmf
  have hi : i.val = (entryIndex t z).val := Nat.mod_eq_of_lt ((entryIndex t z).isLt.trans hsize)
  have he : (entryIndex t z).val = m*b.val + u.val := by change u.val + m*b.val = _; omega
  have hmword : ((parameters t) 0).val = m := Nat.mod_eq_of_lt hmf
  have hd : (div i ((parameters t) 0)).val = b.val := by
    rw [div_val,hi,he,hmword,Nat.mul_add_div hm,Nat.div_eq_of_lt u.isLt,Nat.add_zero]
  have hu : (mod i ((parameters t) 0)).val = u.val := by
    rw [mod_val,hi,he,hmword,Nat.mul_comm m b.val,Nat.mul_add_mod_of_lt u.isLt]
  have hmkr := mark (mod i ((parameters t) 0)) ((parameters t) 1)
    (show (mod i ((parameters t) 0)).val+1 < 2^w by rw [hu]; exact (Nat.succ_le_of_lt u.isLt).trans_lt hmf)
  rw [hu, show ((parameters t) 1).val = t.thickCount from Nat.mod_eq_of_lt hcf] at hmkr
  change (offset (parameters t) i).val = _
  rw [offset,hmkr,word_ext hd,word_ext hu]
  have hslot : slot t reg (entryIndex t z) = finProdFinEquiv (physical t reg z) := by
    simp [slot]
  rw [hslot]
  obtain ⟨b', v | v⟩ := z
  · have hlt : u.val < t.thickCount := v.isLt
    rw [ite_eq_left hlt,zero_mul,add_zero,zero_mul,sub_zero]
    change (word b'.val * word t.stride + word v.val).val = _
    rw [word_mul,word_add,Fin.val_ofNat]
    change (b'.val*t.stride+v.val) % (2^w) = v.val + t.stride * b'.val
    have bound := Nat.mul_le_mul_right t.stride (b'.isLt.trans_le (Nat.le_mul_of_pos_left t.bundles (by decide : 0<2)))
    rw [Nat.succ_mul] at bound
    have fit := reg.outputFits
    change t.outputBase.val+(2*t.bundles)*t.stride ≤ 2^w at fit
    rw [Nat.mod_eq_of_lt (by have := v.isLt.trans_le reg.thickFits; omega)]
    ac_rfl
  · have uval : u.val = t.thickCount+v.val := rfl
    rw [ite_eq_right (by rw [uval]; omega : ¬ u.val < t.thickCount),one_mul,one_mul,uval]
    change ((word b'.val + word t.bundles) * word t.stride +
      (word (t.thickCount+v.val)-word t.thickCount)).val = _
    rw [← word_add,add_sub_cancel_left,word_add,word_mul,word_add,Fin.val_ofNat]
    change ((b'.val+t.bundles)*t.stride+v.val) % (2^w) = v.val + t.stride * (t.bundles+b'.val)
    have bound := Nat.mul_le_mul_right t.stride (show b'.val+t.bundles+1 ≤ 2*t.bundles by have := b'.isLt; omega)
    rw [Nat.succ_mul] at bound
    have fit := reg.outputFits
    change t.outputBase.val+(2*t.bundles)*t.stride ≤ 2^w at fit
    rw [Nat.mod_eq_of_lt (by have := v.isLt.trans_le reg.motifFits; omega)]
    ac_rfl

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleFixedGatherTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The complete key rectangle built by a single fixed native scan

The dense traversal visits the live prefixes of both row classes exactly
once and preserves all padding. The resulting key table has the same
readback and external frame as the bounded row-wise construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM BundleKeys

variable {w : ℕ} (t : KeyTable w) (reg : t.Layout)

private theorem slot_at (b : Fin t.bundles) (i : Fin t.thickCount ⊕ Fin t.motifCount) :
    (slot t reg (entryIndex t (b,i))).val = i.elim
      (fun z ↦ b.val*t.stride+z.val) (fun z ↦ (t.bundles+b.val)*t.stride+z.val) := by
  cases i <;> simp [slot,physical,finProdFinEquiv, Nat.mul_comm,Nat.add_comm]

private theorem live (j : Fin (entryCount t)) :
    ∃ b i, b < 2*t.bundles ∧ i < t.rowSize b ∧ (slot t reg j).val = b*t.stride+i := by
  obtain ⟨⟨b,i | i⟩,rfl⟩ := (entryIndex t).surjective j
  · exact ⟨b.val,i.val,by have := b.isLt; omega,by simp [KeyTable.rowSize,b.isLt],slot_at t reg b (.inl i)⟩
  · exact ⟨t.bundles+b.val,i.val,by have := b.isLt; omega,by simp [KeyTable.rowSize],slot_at t reg b (.inr i)⟩

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLogAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem LogAccess.mono {rd wr rd' wr' : ℕ → Prop} {rs : List (Report w)}
    (r : LogAccess rd wr rs) (reads : ∀ x, rd x → rd' x) (writes : ∀ x, wr x → wr' x) :
    LogAccess rd' wr' rs := ⟨fun a v h ↦ reads _ (r.1 a v h), fun a v h ↦ writes _ (r.2 a v h)⟩

theorem direct_events (before ticks : ℕ) (a v : Word w) (wr : ℕ → Prop) (ha : wr a.val) :
    Reads (fun _ ↦ False) (directEvents before ticks a v) ∧ Writes wr (directEvents before ticks a v) := by
  constructor
  · intro q z hz; simp [directEvents] at hz
  · intro q z hz; simpa [directEvents] using (show wr q.val from by
      simp [directEvents] at hz
      exact hz.1 ▸ ha)

/-- One external write per ordinal, with a fixed number of ticks on each side. -/
theorem direct_scan {Q : Type*} (P : BurstRAM.Program w Q) (fuel before ticks base n : ℕ)
    (value : Word w → Word w) (fit : base+n ≤ 2^w)
    (native : ∀ (m : Memory w) (i : Word w), execute P fuel (P.start i) m [] =
      some ⟨directEvents before ticks ((base : Word w)+i) (value i),some (i+1)⟩)
    (m : Memory w) (rs : List (Report w)) (hr : runSegment P fuel (some 0) m (List.replicate n []) = some rs) :
    LogAccess (fun _ ↦ False) (fun x ↦ base ≤ x ∧ x < base+n) rs := by
  let ev := fun (_ : Memory w) i ↦ directEvents before ticks ((base : Word w)+i) (value i)
  refine (StageFrame.scan P fuel 0 n (fun _ _ ↦ True) ev _ _ (fun _ _ _ m ↦ native m _) ?_
    (Nat.zero_le _) m rs trivial (by simpa only [Nat.sub_zero,Nat.cast_zero] using hr)).2.2
  intro j _ hj _ _
  refine ⟨trivial, direct_events before ticks _ _ _ ?_⟩
  rw [addr_val base j (by omega)]
  omega

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotScanFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External events of a dense native slot scan

Each successful call advances the cursor by one. A memory invariant can
retain initialized input columns while the scan fills its output.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotEventBounds

open BurstRAM SourceTransport

variable {w : ℕ}

/-- Lift the address bounds of one empty-tape call to the entire ordinal scan. -/
theorem scan {Q : Type*} (P : Program w Q) (fuel n : ℕ)
    (events : Memory w → Word w → List (Event w)) (I : Memory w → Prop) (read write : ℕ → Prop)
    (native : ∀ m i, execute P fuel (P.start i) m [] = some ⟨events m i,some (i+1)⟩)
    (step : ∀ j < n, ∀ m, I m → let es := events m (Fin.ofNat (2^w) j)
      Reads read es ∧ Writes write es ∧ I (after m es))
    (m : Memory w) (rs : List (Report w)) (init : I m)
    (run : runSegment P fuel (some 0) m (List.replicate n []) = some rs) :
    Reads read (eventLog rs) ∧ Writes write (eventLog rs) := by
  apply OrdinalRun.footprint P fuel (Fin.ofNat (2^w)) n (fun _ ↦ I) read write _ 0 _ m rs (by simp) init run
  intro j hj m hm bits rep executed
  let i := Fin.ofNat (2^w) j
  have equal := (execute_prefix_unique (native m i)
    (show execute P fuel (P.start i) m ([]++bits) = some rep from executed)).2
  subst rep
  obtain ⟨rd,wr,inv⟩ := step j hj m hm
  refine ⟨congrArg some ?_,inv,rd,wr⟩
  apply Fin.ext; simp [i,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]

end CompressorRecords.SlotEventBounds

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleGatherFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical addresses of the fixed shrinking key gather

Each cursor reads one initialized ID slot, follows that actual ID to a
classifier key and writes exactly the corresponding gathered-key slot.
Unused padding in the ID rectangle has no effect on the footprint.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM PrimedStackRAM SourceTransport BundleKeys
open _root_.OAI.Computability.VPVNP.CompressorRecords.BundleGather.Fixed (live)

variable {w : ℕ}

theorem table_access (t : KeyTable w) (reg : t.Layout) (fit : entryCount t < 2^w) (init : Memory w)
    (legal : ∀ b < 2*t.bundles, ∀ i < t.rowSize b, (init (t.idStart b+i)).val < t.arcCount)
    (rs : List (Report w)) (hr : runSegment ((template visit 0).instantiate w (parameters t)).program 29
      (some 0) init (List.replicate (entryCount t) []) = some rs) :
    LogAccess (fun x ↦ t.idsBase.val ≤ x ∧ x < t.idsBase.val+slots t ∨
      t.keyBase.val ≤ x ∧ x < t.keyBase.val+t.arcCount)
      (fun x ↦ t.outputBase.val ≤ x ∧ x < t.outputBase.val+slots t) rs := by
  let p := parameters t
  let I (mem : Memory w) := ∀ j : Fin (entryCount t), mem (t.idsBase.val+(slot t reg j).val) =
    init (t.idsBase.val+(slot t reg j).val)
  apply SlotEventBounds.scan _ 29 (entryCount t) (events p) I _ _ (native p) _ init rs (fun _ ↦ rfl) hr
  intro j hj mem keep
  let x : Fin (entryCount t) := ⟨j,hj⟩
  let i := word (w := w) j
  let off := offset p i
  have hoff : off.val = (slot t reg x).val := offset_eq t reg fit x
  have hext : slots t = 2*t.bundles*t.stride := by rw [slots,two_mul]
  have ho : off.val < slots t := hoff ▸ (slot t reg x).isLt
  have idsFit : t.idsBase.val+(2*t.bundles)*t.stride ≤ 2^w := reg.idsFit
  have outFit : t.outputBase.val+(2*t.bundles)*t.stride ≤ 2^w := reg.outputFits
  have src : (p 4+off).val = t.idsBase.val+(slot t reg x).val := by
    change (t.idsBase+off).val = _
    rw [Fin.val_add,hoff,Nat.mod_eq_of_lt (by have := (slot t reg x).isLt; omega)]
  have dst : (p 6+off).val = t.outputBase.val+off.val := by
    change (t.outputBase+off).val = _
    rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
  let id := mem (p 4+off).val
  have hid : id.val < t.arcCount := by
    change (mem (p 4+off).val).val < _
    rw [src,keep x]
    obtain ⟨b,z,hb,hz,eq⟩ := live t reg x
    rw [eq,← Nat.add_assoc]; exact legal b hb z hz
  have key : (p 5+id).val = t.keyBase.val+id.val := by
    change (t.keyBase+id).val = _
    rw [Fin.val_add,Nat.mod_eq_of_lt (by have := reg.keysFit; omega)]
  have read : Reads (fun z ↦ t.idsBase.val ≤ z ∧ z < t.idsBase.val+slots t ∨
      t.keyBase.val ≤ z ∧ z < t.keyBase.val+t.arcCount) (events p mem i) := by
    intro addr value h
    simp only [events,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,
      reduceCtorEq,Event.read.injEq,and_false,or_false,false_or] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · left; rw [src]; exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left (slot t reg x).isLt _⟩
    · right; rw [key]; exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left hid _⟩
  have write : Writes (fun z ↦ t.outputBase.val ≤ z ∧ z < t.outputBase.val+slots t) (events p mem i) := by
    intro addr value h
    simp only [events,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,
      reduceCtorEq,Event.write.injEq,and_false,or_false,false_or] at h
    obtain ⟨rfl,_⟩ := h
    rw [dst]; exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left ho _⟩
  refine ⟨read,write,fun k ↦ (SourceTransport.after_outside mem write ?_).trans (keep k)⟩
  have apart : t.idsBase.val+(2*t.bundles)*t.stride ≤ t.outputBase.val ∨
      t.outputBase.val+(2*t.bundles)*t.stride ≤ t.idsBase.val := reg.idsApart
  have := (slot t reg k).isLt
  omega

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPortRankRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

private theorem word_succ (k : ℕ) : Fin.ofNat (2^w) (k+1) = Fin.ofNat _ k+1 := by
  apply Fin.ext
  simp [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]

theorem visit_length (cap : ℕ) : (visit cap).length = 19 + 9*cap := by
  have h (n : ℕ) : (walk n).length = 9*n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [walk, step, ih]; omega
  simp [visit, setup, finish, h]; omega

private theorem div_val (x y : Word w) : (div x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)

private theorem active (x : Word w) : div x x = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · simp [hx, div, BinaryOp.eval]
  · rw [ite_eq_right hx]
    change Fin.ofNat _ (x.val / x.val) = _
    rw [Nat.div_self (Nat.pos_of_ne_zero (fun h ↦ hx (Fin.ext h)))]
    rfl

private theorem lessIndicator (x pivot : Word w) :
    div (div pivot (x+1)) (div pivot (x+1)) = if x < pivot then 1 else 0 := by
  rw [active]
  have hs : (x+1).val = (x.val+1) % (2^w) := by
    simp [Fin.val_add, Nat.add_mod_mod]
  by_cases h : x < pivot
  · have lt : x.val < pivot.val := h
    have hs' := Nat.mod_eq_of_lt (show x.val+1 < 2^w by have := pivot.isLt; omega)
    have hn : div pivot (x+1) ≠ 0 := by
      intro hz
      have := congrArg Fin.val hz
      rw [div_val, hs, hs'] at this
      exact (Nat.ne_of_gt (Nat.div_pos lt (Nat.zero_lt_succ _))) this
    simp [h, hn]
  · have le : pivot.val ≤ x.val := le_of_not_gt h
    have hz : div pivot (x+1) = 0 := by
      apply Fin.ext
      rw [div_val, hs]
      by_cases fit : x.val+1 < 2^w
      · rw [Nat.mod_eq_of_lt fit, Nat.div_eq_of_lt (by omega)]; rfl
      · have top : x.val+1 = 2^w := by have := x.isLt; omega
        rw [top, Nat.mod_self, Nat.div_zero]; rfl
    simp [h, hz]

private theorem setup_trace (p : Fin 6 → Word w) (m : Memory w) (i : Word w) :
    ∃ r, trace p i setup (fun _ ↦ 0) m = some (preEvents p m i,r,m) ∧
      r 0 = i ∧ r 1 = start p m i ∧ r 2 = pivot p m i ∧ r 3 = lengthAt p m i ∧
      r 4 = 0 ∧ r 5 = 1 := by
  simp (config := {decide := true}) [setup, preEvents, owner, pivot, start, lengthAt,
    trace, Op.effect, BinaryOp.eval, Function.update]
  rfl

private theorem step_trace (p : Fin 6 → Word w) (m : Memory w) (i : Word w)
    (r : Regs w 9) (h1 : r 5 = 1) :
    let live := if r 3 = 0 then 0 else (1 : Word w)
    let lt := if m (r 1).val < r 2 then (1 : Word w) else 0
    ∃ s, trace p i step r m =
      some ([.read (r 1) (m (r 1).val),.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick],s,m) ∧
      s 0 = r 0 ∧ s 1 = r 1+1 ∧ s 2 = r 2 ∧ s 3 = r 3-live ∧
      s 4 = r 4+live*lt ∧ s 5 = 1 := by
  dsimp only
  simp (config := {decide := true}) [step, trace, Op.effect, Function.update, h1,
    BinaryOp.eval] at *
  refine ⟨active (r 3), ?_⟩
  change div (r 3) (r 3) * div (div (r 2) (m (r 1).val + 1)) (div (r 2) (m (r 1).val + 1)) = _
  rw [active, lessIndicator]
  split <;> simp_all

private theorem walk_trace (p : Fin 6 → Word w) (m : Memory w) (i : Word w)
    (cap : ℕ) (r : Regs w 9) (hone : r 5 = 1) :
    ∃ s, trace p i (walk cap) r m = some (walkEvents m (r 1) cap,s,m) ∧
      s 0 = r 0 ∧ s 5 = 1 ∧ s 4 = r 4 +
        Fin.ofNat _ (((samples m (r 1) cap).take (r 3).val).countP fun x ↦ decide (x < r 2)) := by
  induction cap generalizing r with
  | zero => exact ⟨r, rfl, rfl, hone, by simp [samples]⟩
  | succ n ih =>
    obtain ⟨s, hs, h0, hptr, hpiv, hrem, hacc, hu⟩ := step_trace p m i r hone
    obtain ⟨t, ht, h0', hu', hv⟩ := ih s hu
    refine ⟨t, ?_, h0'.trans h0, hu', ?_⟩
    · simp [walk, trace_append, hs, ht, walkEvents, hptr]
    rw [hv, hacc, hptr, hpiv, hrem]
    by_cases hr : r 3 = 0
    · simp [hr]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ hr (Fin.ext h))
      have hleft : (r 3-1).val = k := by rw [Fin.val_sub_one_of_ne_zero hr, hk]; omega
      simp only [hr, ite_false, if_false, hleft, samples, hk, List.take_succ_cons, one_mul, List.countP_cons]
      by_cases hlt : m (r 1).val < r 2
      · simp only [hlt, decide_true, ite_true, if_true, word_succ]
        ac_rfl
      · simp [hlt]

private theorem finish_trace (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (r : Regs w 9)
    (h0 : r 0 = i) (hu : r 5 = 1) :
    ∃ s, trace p i finish r m = some (finalEvents p i (r 4),s,writeMemory m (p 5+i) (r 4)) ∧
      s 0 = i+1 := by
  simp (config := {decide := true}) [finish, trace, Op.effect, BinaryOp.eval,
    finalEvents, Function.update, h0, hu]

private theorem walk_stats (m : Memory w) (ptr : Word w) (cap : ℕ) (tail : List (Event w)) :
    countProbes (walkEvents m ptr cap ++ tail) = cap + countProbes tail ∧
      (walkEvents m ptr cap ++ tail).length = 9*cap + tail.length ∧
      after m (walkEvents m ptr cap ++ tail) = after m tail := by
  induction cap generalizing ptr with
  | zero => simp [walkEvents]
  | succ n ih =>
    obtain ⟨hp,hl,hm⟩ := ih (ptr+1)
    refine ⟨?_, ?_, hm⟩
    · change 1 + countProbes (walkEvents m (ptr+1) n ++ tail) = _; omega
    · change (walkEvents m (ptr+1) n ++ tail).length + 9 = _; omega

/-- Actual native execution on arbitrary external words, including unused row
cells equal to the largest representable word. -/
theorem run_one (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (cap : ℕ) :
    let M := (template (visit cap) 0).instantiate w p
    ∃ es, execute M.program (1+(visit cap).length) (M.program.start i) m [] = some ⟨es,some (i+1)⟩ ∧
      after m es = writeMemory m (p 5+i) (result p m i cap) ∧ countProbes es = cap+4 ∧
      es.length = (visit cap).length := by
  obtain ⟨r,hs,h0,hptr,hpiv,hrem,hacc,hu⟩ := setup_trace p m i
  obtain ⟨s,hw,hs0,hsu,hs4⟩ := walk_trace p m i cap r hu
  obtain ⟨t,hf,hret⟩ := finish_trace p m i s (hs0.trans h0) hsu
  have heq : s 4 = result p m i cap := by simpa only [result,row,hptr,hpiv,hrem,hacc,zero_add] using hs4
  rw [heq] at hf
  let tail := finalEvents p i (result p m i cap)
  obtain ⟨hp,hl,hm⟩ := walk_stats m (r 1) cap tail
  refine ⟨preEvents p m i ++ (walkEvents m (r 1) cap ++ tail), ?_, hm, ?_, ?_⟩
  · change execute ((template (visit cap) 0).instantiate w p).program (1+(visit cap).length)
      ⟨_, i, fun _ ↦ 0, fun _ ↦ 0⟩ m [] = _
    rw [execute_template, run_eq_trace, visit, trace_append, trace_append, hs]
    simp [hw,hf,hret,List.append_assoc,tail]
  · change 1+(1+(1+countProbes (walkEvents m (r 1) cap ++ tail))) = _
    change countProbes (walkEvents m (r 1) cap ++ tail) = cap+1 at hp
    omega
  · rw [List.length_append, visit_length, hl]
    change 15+(9*cap+4) = _
    omega

end CompressorRecords.PortRankRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleRankFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Probe addresses of the absolute-port rank scan

A ranking call reads the owner and pivot, reads the owner's count and then
scans the whole fixed-stride row, including its padding. Its only write is
the rank indexed by the visiting old port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRankRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRankRAM (preEvents)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRankRAM (walkEvents)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRankRAM (finalEvents)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRankRAM (setup_trace)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRankRAM (walk_trace)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRankRAM (finish_trace)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRankRAM (word_succ)

variable {w : ℕ}

private theorem native_events (p : Fin 6 → Word w) (cap : ℕ) (m : Memory w) (i : Word w) :
    let P := ((template (visit cap) 0).instantiate w p).program
    execute P (1+(visit cap).length) (P.start i) m [] = some ⟨exactEvents p cap m i,some (i+1)⟩ := by
  obtain ⟨r,hs,h0,hptr,hpiv,hrem,hacc,hu⟩ := setup_trace p m i
  obtain ⟨s,hw,hs0,hsu,hs4⟩ := walk_trace p m i cap r hu
  obtain ⟨t,hf,hret⟩ := finish_trace p m i s (hs0.trans h0) hsu
  have val : s 4 = result p m i cap := by simpa only [result,row,hptr,hpiv,hrem,hacc,zero_add] using hs4
  rw [val] at hf
  change execute ((template (visit cap) 0).instantiate w p).program (1+(visit cap).length)
    ⟨_,i,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template,run_eq_trace,visit,trace_append,trace_append,hs]
  simp [hw,hf,hret,hptr,exactEvents,List.append_assoc]

private theorem walk_access (m : Memory w) (ptr : Word w) (cap : ℕ) (rd : ℕ → Prop)
    (live : ∀ j < cap, rd (ptr+Fin.ofNat (2^w) j).val) :
    Reads rd (walkEvents m ptr cap) ∧ Writes (fun _ ↦ False) (walkEvents m ptr cap) := by
  induction cap generalizing ptr with
  | zero => simp [walkEvents,Reads,Writes]
  | succ n ih =>
    have later (j : ℕ) (hj : j < n) : rd (ptr+1+Fin.ofNat (2^w) j).val := by
      have eq : ptr+1+Fin.ofNat (2^w) j = ptr+Fin.ofNat (2^w) (j+1) := by
        rw [word_succ,add_right_comm,add_assoc]
      rw [eq]; exact live _ (by omega)
    obtain ⟨rs,ws⟩ := ih (ptr+1) later
    constructor <;> intro a v h
    · rw [walkEvents] at h
      rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq,Event.read.injEq] at h
        obtain ⟨rfl,_⟩ := h
        simpa using live 0 (Nat.zero_lt_succ n)
      · exact rs a v h
    · rw [walkEvents] at h
      rcases List.mem_append.mp h with h | h
      · simp at h
      · exact ws a v h

private theorem row_access (p : Fin 6 → Word w) (cap : ℕ) (m : Memory w) (i : Word w) (rd wr : ℕ → Prop)
    (bounds : ∀ x ∈ inputs p m i cap, rd x.val) (dest : wr (p 5+i).val) :
    Reads rd (exactEvents p cap m i) ∧ Writes wr (exactEvents p cap m i) := by
  obtain ⟨walkRd,walkWr⟩ := walk_access m (start p m i) cap rd fun j hj ↦
    bounds _ (List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))
  constructor <;> intro a v h
  · rcases List.mem_append.mp h with h | h
    · simp only [preEvents,List.mem_cons,List.not_mem_nil,or_false,false_or,reduceCtorEq,Event.read.injEq] at h
      rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact bounds _ (by simp [inputs])
    · rcases List.mem_append.mp h with h | h
      · exact walkRd a v h
      · simp [finalEvents] at h
  · rcases List.mem_append.mp h with h | h
    · simp [preEvents] at h
    · rcases List.mem_append.mp h with h | h
      · exact (walkWr a v h).elim
      · simp only [finalEvents,List.mem_cons,List.not_mem_nil,or_false,false_or,reduceCtorEq,Event.write.injEq] at h
        exact h.1 ▸ dest

/-- Accesses in every report of an actual completed native ranking scan. -/
theorem scan_access (p : Fin 6 → Word w) (init : Memory w) (cap A : ℕ)
    (reg : Regions p init cap A) (rd wr : ℕ → Prop)
    (read : ∀ j < A, ∀ x ∈ inputs p init (Fin.ofNat _ j) cap, rd x.val)
    (write : ∀ j < A, wr ((p 5).val+j)) (rs : List (Report w))
    (run : runSegment ((template (visit cap) 0).instantiate w p).program (1+(visit cap).length)
      (some 0) init (List.replicate A []) = some rs) : Reads rd (eventLog rs) ∧ Writes wr (eventLog rs) := by
  let I (mem : Memory w) := ∀ j < A, owner p mem (Fin.ofNat _ j) = owner p init (Fin.ofNat _ j)
  apply SlotEventBounds.scan _ _ A (exactEvents p cap) I rd wr (native_events p cap) _ init rs (fun _ _ ↦ rfl) run
  intro j hj mem same
  let i := Fin.ofNat (2^w) j
  have hd : (p 5+i).val = (p 5).val+j := by
    rw [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt (by have := reg.outputFits; omega)]
  have equal : inputs p mem i cap = inputs p init i cap := by simp only [inputs,start,same j hj,i]
  obtain ⟨hr,hw⟩ := row_access p cap mem i rd wr (fun x hx ↦ read j hj x (equal ▸ hx)) (hd ▸ write j hj)
  refine ⟨hr,hw,fun k hk ↦ ?_⟩
  obtain ⟨es,he,afterEq,_,_⟩ := run_one p mem i cap
  obtain ⟨rfl,_⟩ := Report.mk.inj (Option.some.inj (he.symm.trans (native_events p cap mem i)))
  have src := reg.reads k hk (p 0+Fin.ofNat _ k) (by simp [inputs])
  unfold owner at *
  rw [afterEq,writeMemory,ite_eq_right (by omega)]
  exact same k hk

end CompressorRecords.PortRankRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleTableReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Typed readback of the complete rectangular bundle key table

The ID rows in the post-memory of the native append pass supply the addresses
for the complete key-gathering schedule. Every live cell of the resulting
rectangle contains the key of the corresponding thick wire or motif. The
whole schedule costs four calls-plus-probes per original arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather

open Compression Compression.PackingData BurstRAM BundleLists BundleRank BundleKeys

variable {V H Tag L : Type} {n d c A w N J : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

omit [AddCommGroup Tag] [AddCommGroup L] in
private theorem size_index (p : Fin 6 → Word w) (keys out widths : Word w) (b : Bucket V Tag L d) :
    (table A n d c p keys out widths).rowSize (bucketIndex site b).val = rowLength (c := c) b := by
  cases b with
  | inl b =>
    change (if (portIndex site b).val < n*d then _ else _) = _
    rw [ite_eq_left (portIndex site b).isLt]; rfl
  | inr b =>
    change (if n*d+(portIndex site b).val < n*d then _ else _) = _
    rw [ite_eq_right (by omega)]; rfl

variable (p : Fin 6 → Word w) (keys out widths : Word w)
local notation "T" => table A n d c p keys out widths

omit [AddCommGroup Tag] [AddCommGroup L] in
private theorem idStart_eq (reg : (T).Layout) (hn : n*d+n*d ≤ 2^w) (b : Bucket V Tag L d) :
    (T).idStart (bucketIndex site b).val = (rowAt p (Fin.ofNat _ (bucketIndex site b).val)).val := by
  let i := (bucketIndex site b).val
  have hi : i < n*d+n*d := (bucketIndex site b).isLt
  have fit := reg.idsFit
  change (p 5).val + (2*(n*d))*(p 4).val ≤ 2^w at fit
  change (p 5).val + i*(p 4).val = (p 5+Fin.ofNat (2^w) i * p 4).val
  rw [Fin.val_add, Fin.val_mul, Fin.val_ofNat, Nat.mod_eq_of_lt (hi.trans_le hn), Nat.add_mod_mod]
  by_cases hs : (p 4).val = 0
  · simp [hs, Nat.mod_eq_of_lt (p 5).isLt]
  · have h := Nat.mul_le_mul_right (p 4).val (show i+1 ≤ 2*(n*d) by omega)
    rw [Nat.succ_mul] at h
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem id_at (reg : (T).Layout) (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w)
    (b : Bucket V Tag L d) (mem : Memory w) (stored : Stored P arcs site p mem)
    (i : Fin (arcList (w := w) P arcs site b).length) :
    (mem ((T).idStart (bucketIndex site b).val+i.val)).val = (arcs (ordinalEquiv P arcs site hA hn b i).val).val := by
  rw [idStart_eq site p keys out widths reg hn b, (stored b).2 i]
  change ((arcList P arcs site b).get i).val = _
  rw [ordinalEquiv_id P arcs site hA hn, Fin.val_ofNat, Nat.mod_eq_of_lt ((arcs _).isLt.trans_le hA)]

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

private theorem size_arcList (hc : 2 ≤ c) (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w)
    (b : Bucket V Tag L d) :
    (T).rowSize (bucketIndex site b).val = (arcList (w := w) P arcs site b).length :=
  (size_index site p keys out widths b).trans (arcList_length P arcs site hc hA hn b).symm

private theorem table_legal (hc : 2 ≤ c) (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w) (reg : (T).Layout)
    (initial : Memory w) (stored : Stored P arcs site p initial) (j : ℕ) (hj : j < 2*(T).bundles)
    (i : ℕ) (hi : i < (T).rowSize j) :
    (initial ((T).idStart j+i)).val < (T).arcCount := by
  have size := size_arcList P arcs site p keys out widths hc hA hn
  change j < 2*(n*d) at hj
  obtain ⟨b,hb⟩ := (bucketIndex site (d := d)).surjective ⟨j,by omega⟩
  have he : (bucketIndex site b).val = j := congrArg Fin.val hb
  let k : Fin (arcList (w := w) P arcs site b).length := ⟨i, by rwa [← size b, he]⟩
  exact he ▸ (id_at P arcs site p keys out widths reg hA hn b initial stored k).trans_lt (arcs _).isLt

end CompressorRecords.BundleGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native classification of old segments in a shrinking pass

For each old outgoing port, the worker follows the actual incidence once and
reads the shrinking placement at both endpoints. It emits a bundle identifier
and a key for the segment's order within that bundle. Thick-to-thick wires use
the source owner and old outgoing slot. The other wires use the thin endpoint's
assigned bundle. The old width column is already indexed by this same port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open ShrinkRAM (div mod select)

variable {w : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem visit_trace (p : Fin 11 → Word w) (m : Memory w) (i : Word w) :
    ∃ rs, trace p i visit (fun _ ↦ 0) m = some (events p m i,rs,update p m i) ∧ rs 0 = i+1 := by
  simp (config := {decide := true}) [visit, classify, readColumn, writeColumn, events, update, bucket,
    key, decode, readValue, readAddress, sourceSite, targetSite, select, div, mod, trace, Op.effect,
    BinaryOp.eval, Function.update, List.replicate_succ]
  rfl

/-- The actual interpreter returns the next source port and the six reads
followed by two writes, with fresh private registers on every call. -/
theorem visit_native (p : Fin 11 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program (1 + visit.length) (M.program.start i) m [] =
      some ⟨events p m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hr⟩ := visit_trace p m i
  let M := (template visit 0).instantiate w p
  change execute M.program (1 + visit.length) ⟨M.entry, i, fun _ ↦ 0, fun _ ↦ 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hr]

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The persistent cursor and memory frame of the preimage pass

Every successful call checks the owner and the current row length before its two
writes. Thus a scan in one descriptor level preserves other levels' tables, even
when the initial contents of the latter are arbitrary. The persistent cursor
advances once per call, including in a partial scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem collectPreimage_reject (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w)
    (bad : ¬ (i < pub 0 ∧ ownerAt pub mem i < pub 2 ∧ mem (countAt pub (ownerAt pub mem i)).val < pub 4)) :
    let M := (template collectPreimage 3).instantiate w pub
    execute M.program 23 (M.program.start i) mem [] = none := by
  change execute ((template collectPreimage 3).instantiate w pub).program (1 + collectPreimage.length)
    ⟨_, i, fun _ => 0, fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace, collectPreimage_invalid pub i _ mem bad]
  rfl

end CompressorRecords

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

namespace Shape

variable (s : Shape)

variable {w : ℕ}

/-- All count/row, gather, and rank layout conditions follow from the final
address bound and the position of the old width array. -/
theorem regions (T : IncidenceDirectory w) (shr : Fin 14 → Word w) (hv : 0 < s.vertices)
    (before : T.width.val+s.A ≤ s.origin) (room : s.stop<2^w) :
    RowRegions (s.collectBank w) ∧ (s.gatheredTable w T).Layout ∧
      RankLayout (s.collectBank w) (Fin.ofNat _ s.key) (Fin.ofNat _ s.gathered) (Fin.ofNat _ s.ranks) s.A (2*s.B) := by
  have v := s.values T shr hv room
  let q := s.collectBank w
  have own : (q 1).val = s.owner := v.owner
  have hkey : (Fin.ofNat (2^w) s.key).val = s.key := v.key
  have big : 2^(Shrink.colors s.degreeBits)*2^s.degreeBits/4 ≤ s.Q := by unfold Q cap pieceCount; omega
  have arith : s.origin+s.A ≤ s.key ∧ s.key+s.A ≤ s.counts ∧ s.counts+2*s.B = s.ids ∧
      s.ids+2*s.B*s.Q = s.gathered ∧ s.gathered+2*s.B*s.Q = s.ranks ∧ s.ranks+s.A = s.stop := by
    exact ⟨le_rfl, by change s.origin+s.A+s.A ≤ s.origin+2*s.A; omega,rfl,rfl,rfl,rfl⟩
  obtain ⟨hok,hkc,hci,hig,hgr,hrs⟩ := arith
  have hreg : RowRegions q := by
    constructor
    · rw [own,v.count,v.counts]; change s.origin+s.A ≤ _; omega
    · rw [v.counts,v.buckets,v.ids]; omega
    · rw [v.ids,v.buckets,v.stride]; omega
  let K := s.gatheredTable w T
  have idsEnd : K.idStart (2*K.bundles) = s.gathered := by
    change ((s.collectBank w) 5).val+2*s.B*((s.collectBank w) 4).val = _
    rw [v.ids,v.stride,hig]
  have outEnd : K.outStart (2*K.bundles) = s.ranks := by
    change (Fin.ofNat (2^w) s.gathered).val+2*s.B*((s.collectBank w) 4).val = _
    rw [v.gathered,v.stride,hgr]
  have kg : K.Layout := by
    constructor
    · change 2^(Shrink.colors s.degreeBits)*2^s.degreeBits/4 ≤ ((s.collectBank w) 4).val
      rw [v.stride]; exact big
    · exact v.stride.ge
    · rw [idsEnd]; omega
    · rw [outEnd]; omega
    · change (Fin.ofNat (2^w) s.key).val+s.A ≤ _; rw [hkey]; omega
    · left; rw [idsEnd]; exact v.gathered.ge
    · left; change (Fin.ofNat (2^w) s.key).val+s.A ≤ (Fin.ofNat (2^w) s.gathered).val; rw [hkey,v.gathered]; omega
    · left; change T.width.val+s.A ≤ (Fin.ofNat (2^w) s.gathered).val; rw [v.gathered]; omega
  refine ⟨hreg,kg,?_⟩
  have own' : ((s.collectBank w) 1).val = s.origin := v.owner
  constructor
  · left; rw [own',v.gathered]; omega
  · left; rw [v.counts,v.gathered]; omega
  · rw [v.ranks]; omega
  · left; rw [own',v.ranks]; omega
  · left; rw [v.counts,v.ranks]; omega
  · left; rw [hkey,v.ranks]; omega
  · left; rw [v.gathered,v.stride,v.ranks,hgr]

end Shape

end CompressorRecords.ShrinkRankSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePreparation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem clearVisit_native (base i : Word w) (mem : Memory w) :
    let M := (template clearOps 0).instantiate w (fun _ => base)
    execute M.program 8 (M.program.start i) mem [] = some (clearReport base i) := by
  let M := (template clearOps 0).instantiate w (fun _ => base)
  change execute M.program (1 + clearOps.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace]
  simp (config := { decide := true }) [clearOps, trace, Op.effect, BinaryOp.eval,
    Function.update, clearReport]
  rfl

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFillFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe addresses in the shrinking slot array passes

The append pass reads the owner and count columns and writes the count and row
columns. Scattering the resulting real rows, or the base-mate permutation, reads
the forward column and writes the inverse column. These bounds apply to the
actual chronological event log, so a scheduler can change unrelated control cells
and replay the same native calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotFillFootprint

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectPreimage_reject)
open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

variable {w : ℕ}

private theorem append_visit {p : Fin 6 → Word w} (regions : RowRegions p) (m : Memory w) (i : Word w)
    (hi : i < p 0) (ho : ownerAt p m i < p 2) (hcap : m (countAt p (ownerAt p m i)).val < p 4) :
    Reads (AppendReads p) (collectEvents p m i) ∧ Writes (AppendWrites p) (collectEvents p m i) := by
  let u := ownerAt p m i
  let len := m (countAt p u).val
  have hb := regions.ownersBeforeCounts
  have hw := (p 3).isLt
  have hfit := regions.rowsFit
  change i.val < (p 0).val at hi
  change u.val < (p 2).val at ho
  change len.val < (p 4).val at hcap
  have oaddr : InColumn (p 1).val (p 0).val (p 1 + i).val := by
    rw [InColumn, Fin.val_add, Nat.mod_eq_of_lt (by omega)]; omega
  have caddr : InColumn (p 3).val (p 2).val (countAt p u).val := by
    rw [InColumn, countAt_val regions ho]; omega
  have mul := Nat.mul_le_mul_right (p 4).val (Nat.succ_le_of_lt ho)
  rw [Nat.succ_mul] at mul
  have daddr : InColumn (p 5).val ((p 2).val*(p 4).val) (rowAt p u + len).val := by
    rw [InColumn, Fin.val_add, rowAt_val regions ho, Nat.mod_eq_of_lt (by omega)]; omega
  constructor <;> intro a v h
  · simp only [collectEvents, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
      Event.read.injEq] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inl oaddr
    · exact .inr caddr
  · simp only [collectEvents, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
      Event.write.injEq] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inr daddr
    · exact .inl caddr

/-- Native append bounds for a successful partial or complete scan. The guards
on each call suffice for these bounds even with arbitrary starting memory. -/
theorem append_run {p : Fin 6 → Word w} (regions : RowRegions p) {m : Memory w} {i : Word w}
    {steps : ℕ} {rs : List (Report w)}
    (run : runSegment ((template collectPreimage 3).instantiate w p).program 23 (some i) m
      (List.replicate steps []) = some rs) :
    Reads (AppendReads p) (eventLog rs) ∧ Writes (AppendWrites p) (eventLog rs) := by
  induction steps generalizing m i rs with
  | zero =>
    change some [] = some rs at run
    cases run
    simp [eventLog, Reads, Writes]
  | succ steps ih =>
    rw [List.replicate_succ, runSegment] at run
    by_cases ok : i < p 0 ∧ ownerAt p m i < p 2 ∧ m (countAt p (ownerAt p m i)).val < p 4
    · rw [collectPreimage_native p m i ok.1 ok.2.1 ok.2.2] at run
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp run
      obtain ⟨tr, tw⟩ := ih ht
      obtain ⟨hr, hw⟩ := append_visit regions m i ok.1 ok.2.1 ok.2.2
      exact ⟨fun a v h => (List.mem_append.mp h).elim (hr a v) (tr a v),
        fun a v h => (List.mem_append.mp h).elim (hw a v) (tw a v)⟩
    · rw [collectPreimage_reject p m i ok] at run
      cases run

open SlotLevel

end CompressorRecords.SlotFillFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSetupFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addresses accessed while preparing a shrinking state's bundle lists

The preliminary placement and classification read their old input columns.
Their writes, as well as all counter clears and bounded appends, lie in the
new shrinking arena. This permits each native segment to run with the
scheduler control memory overlaid below the data.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression PrimedStackRAM SourceTransport

variable {w a g : ℕ}

namespace Run

variable {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : Run X T start m)

local notation "N" => Fintype.card X.Base
local notation "S" => N*2^(packingLaneBits a g)
local notation "A" => S*2^a
local notation "Z" => plan X start
local notation "sh" => placementBank X T start
local notation "q" => ShrinkRankSpace.Shape.collectBank (plan X start) w

theorem clear_access (room : stop X start < 2^w) :
    LogAccess (fun _ ↦ False) (Within (Z).counts (Z).ids) r.clear := by
  have fit := (range_bounds X start).2.2.2.trans_lt room
  have hv := (Z).values T sh Fintype.card_pos fit
  have hb : (Z).counts+2*(Z).B ≤ 2^w := by
    change (Z).counts+2*(Z).B+(Z).rectangleSize+(Z).rectangleSize+(Z).A < 2^w at fit
    omega
  exact direct_scan _ 8 4 2 (Z).counts (2*(Z).B) (fun _ ↦ (0 : Word w)) hb
    (fun mem i ↦ SliceRAM.clearVisit_native (q 3) i mem) _ _ r.ranking.clear

theorem append_access (room : stop X start < 2^w) :
    LogAccess (Within (rankBase X start) (Z).ids) (Within (Z).counts (Z).gathered) r.append := by
  have h := range_bounds X start
  have fit := h.2.2.2.trans_lt room
  have hv := (Z).values T sh Fintype.card_pos fit
  have before := (r.greedy.old 5).trans (h.1.trans h.2.1)
  have reg := ((Z).regions T sh Fintype.card_pos before fit).1
  have raw := SlotFillFootprint.append_run reg r.ranking.ranked.append
  have own : (q 1).val = rankBase X start := hv.owner
  have cend : (Z).counts+2*(Z).B = (Z).ids := rfl
  have rend : (Z).ids+2*(Z).B*(Z).Q = (Z).gathered := rfl
  have cstart : rankBase X start+2*A = (Z).counts := rfl
  apply LogAccess.mono raw
  · intro x hx
    rcases hx with ⟨hx₁,hx₂⟩ | ⟨hx₁,hx₂⟩
    · rw [own,hv.count] at *; change x < rankBase X start+A at hx₂; exact ⟨hx₁,by omega⟩
    · rw [hv.counts] at hx₁ hx₂; rw [hv.buckets] at hx₂; exact ⟨by omega,by omega⟩
  · intro x hx
    rcases hx with ⟨hx₁,hx₂⟩ | ⟨hx₁,hx₂⟩
    · rw [hv.counts] at hx₁ hx₂; rw [hv.buckets] at hx₂; exact ⟨hx₁,by omega⟩
    · rw [hv.ids] at hx₁ hx₂; rw [hv.buckets,hv.stride,rend] at hx₂; exact ⟨by omega,hx₂⟩

end Run

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkRankAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical read and write regions for bundle gather and rank

The stored lists prove that every followed ID belongs to the old port range.
The rank scan's owner array is still readable after ranking, which identifies
each scanned key row before the rank was written.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput.Run

open BurstRAM PrimedStackRAM Compression Compression.PackingData BundleKeys BundleGather
open ShrinkRankSpace BundleLists PortRankRAM
open _root_.OAI.Computability.VPVNP.CompressorRecords.BundleGather (table_legal)
open scoped Classical

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : Run X T start m)

local notation "Z" => plan X start
local notation "A" => Shape.A (plan X start)
local notation "B" => Shape.B (plan X start)
local notation "Q" => Shape.Q (plan X start)
local notation "sh" => placementBank X T start
local notation "q" => Shape.collectBank (plan X start) w
local notation "keyHead" => Fin.ofNat (2^w) (Shape.key (plan X start))
local notation "out" => Fin.ofNat (2^w) (Shape.gathered (plan X start))
local notation "dest" => Fin.ofNat (2^w) (Shape.ranks (plan X start))
local notation "K" => Shape.gatheredTable (plan X start) w T
local notation "R" => BundleGather.rankPublic q keyHead out dest
local notation "P" => X.packingData
local notation "O" => oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "MS" => after r.greedy.post (eventLog r.sites)
local notation "ML" => after (after (after MS (eventLog r.clear)) (eventLog r.classify)) (eventLog r.append)
local notation "MG" => after ML (eventLog r.gather)

theorem gather_access (room : stop X start < 2^w) :
    LogAccess (fun z ↦ (Z).key ≤ z ∧ z < (Z).gathered)
      (fun z ↦ (Z).gathered ≤ z ∧ z < (Z).ranks) r.gather := by
  obtain ⟨h₁,h₂,_,h₄⟩ := range_bounds X start
  have fit := h₄.trans_lt room
  have val := (Z).values T sh Fintype.card_pos fit
  have scalar := (Z).scalarFits Fintype.card_pos fit
  obtain ⟨_,layout,_⟩ := (Z).regions T sh Fintype.card_pos ((r.greedy.old 5).trans (h₁.trans h₂)) fit
  have hn : B+B ≤ 2^w := by have := scalar.2.1; omega
  have stored : Stored P O sites q ML := by
    intro b
    exact r.ranking.ranked.lists.rows _ (show (bucketIndex sites b).val % (2^w) < (q 2).val by
      rw [Nat.mod_eq_of_lt ((bucketIndex sites b).isLt.trans_le hn),val.buckets,two_mul]
      exact (bucketIndex sites b).isLt)
  have count : Fixed.entryCount K = A := by
    change B*(2^(Shrink.colors a)*2^a/4+Q)=A
    rw [Nat.mul_add]; exact bundle_rows_total ..
  have legal := table_legal P O sites q keyHead out T.width (State.two_le_packingColors a)
    scalar.1.le hn layout ML stored
  have raw := Fixed.table_access K layout (count ▸ scalar.1) ML legal r.gather (count ▸ r.ranking.ranked.gather)
  have hs : Fixed.slots K = (Z).rectangleSize := by
    change (B+B)*(q 4).val = (2*B)*Q
    rw [val.stride,two_mul]
  have hg : (Z).ids+(Z).rectangleSize = (Z).gathered := rfl
  have hr : (Z).gathered+(Z).rectangleSize = (Z).ranks := rfl
  have hk : (Z).key+A ≤ (Z).ids := by
    change rankBase X start+A+A ≤ rankBase X start+2*A+2*B; omega
  have ids : (K).idsBase.val = (Z).ids := val.ids
  have keys : (K).keyBase.val = (Z).key := val.key
  have dst : (K).outputBase.val = (Z).gathered := val.gathered
  apply LogAccess.mono raw
  · intro z hz; rcases hz with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · rw [ids] at lo hi; rw [hs,hg] at hi; exact ⟨by omega,hi⟩
    · change z < (K).keyBase.val+A at hi; rw [keys] at lo hi; exact ⟨lo,by omega⟩
  · intro z hz; rw [dst,hs,hr] at hz; exact hz

theorem rank_access (room : stop X start < 2^w) :
    LogAccess (fun z ↦ rankBase X start ≤ z ∧ z < (Z).ranks)
      (fun z ↦ (Z).ranks ≤ z ∧ z < widthBase X start) r.rank := by
  obtain ⟨h₁,h₂,_,h₄⟩ := range_bounds X start
  have fit := h₄.trans_lt room
  have val := (Z).values T sh Fintype.card_pos fit
  have hA := ((Z).scalarFits Fintype.card_pos fit).1
  have ownHead : (R 0).val = rankBase X start := val.owner
  have keyVal : (R 1).val = (Z).key := val.key
  have rowHead : (R 2).val = (Z).gathered := val.gathered
  have stride : (R 3).val = Q := val.stride
  have countHead : (R 4).val = (Z).counts := val.counts
  have rankHead : (R 5).val = (Z).ranks := val.ranks
  have keyNat : rankBase X start+A = (Z).key := rfl
  have countNat : rankBase X start+2*A = (Z).counts := rfl
  have idNat : (Z).counts+2*B = (Z).ids := rfl
  have gatheredNat : (Z).ids+(2*B)*Q = (Z).gathered := rfl
  have rankNat : (Z).gathered+(2*B)*Q = (Z).ranks := rfl
  have top : (Z).ranks+A < 2^w := fit
  have ownerBound (j : ℕ) (hj : j < A) : (owner R MG (Fin.ofNat _ j)).val < 2*B := by
    let x : Fin A := ⟨j,hj⟩
    let e := (O).symm x
    have he : (O e).val = j := congrArg Fin.val ((O).apply_symm_apply x)
    have stored := r.ranking.owners e
    change r.rankPost ((R 0).val+(O e).val) = _ at stored
    rw [he] at stored
    have low := r.ranking.ranked.rank.frame ((R 0).val+j) (.inl (by change _ < (R 5).val; omega))
    change r.rankPost ((R 0).val+j) = MG ((R 0).val+j) at low
    rw [PortRankRAM.owner,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega),← low,stored]
    have hb : (bucketIndex sites (bucketOf P e)).val < B+B := (bucketIndex sites _).isLt
    exact (Nat.mod_le ..).trans_lt (by omega)
  have rd (j : ℕ) (hj : j < A) (v : Word w) (hv : v ∈ inputs R MG (Fin.ofNat _ j) Q) :
      rankBase X start ≤ v.val ∧ v.val < (Z).ranks := by
    let i := Fin.ofNat (2^w) j
    let u := owner R MG i
    have hu : u.val < 2*B := ownerBound j hj
    have hi : i.val = j := Nat.mod_eq_of_lt (hj.trans hA)
    change v ∈ [R 0+i,R 1+i,R 4+u] ++ (List.range Q).map (fun z ↦ PortRankRAM.start R MG i + Fin.ofNat _ z) at hv
    rcases List.mem_append.mp hv with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl
      · rw [Fin.val_add,ownHead,hi,Nat.mod_eq_of_lt (by omega)]; exact ⟨by omega,by omega⟩
      · rw [Fin.val_add,keyVal,hi,Nat.mod_eq_of_lt (by omega)]; exact ⟨by omega,by omega⟩
      · rw [Fin.val_add,countHead,Nat.mod_eq_of_lt (by omega)]; exact ⟨by omega,by omega⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      have hz' := List.mem_range.mp hz
      have hh := Nat.mul_le_mul_right Q hu
      rw [Nat.succ_mul] at hh
      have addr : (PortRankRAM.start R MG i+Fin.ofNat _ z).val = (Z).gathered+u.val*Q+z := by
        change (R 2+u*R 3+Fin.ofNat _ z).val = _
        rw [Fin.val_add,Fin.val_add,Fin.val_mul,Fin.val_ofNat,rowHead,stride,
          Nat.mod_eq_of_lt (by omega : u.val*Q < 2^w),
          Nat.mod_eq_of_lt (by omega : (Z).gathered+u.val*Q < 2^w),
          Nat.mod_eq_of_lt (by omega : z < 2^w),Nat.mod_eq_of_lt (by omega)]
      rw [addr]; exact ⟨by omega,by omega⟩
  have reg : Regions R MG Q A := ⟨by rw [rankHead]; exact top.le,
    fun j hj x hx ↦ .inl (by rw [rankHead]; exact (rd j hj x hx).2)⟩
  exact scan_access R MG Q A reg _ _ rd (fun j hj ↦ by rw [rankHead]; exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)
    r.rank r.ranking.ranked.rank.executed

end CompressorRecords.ShrinkInput.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkPreparationAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Guarded source traces for the six bundle preparation visits

Every report returns the next ordinal. Reads stay within the original
level's data and the allocated arena. Writes begin at the shrinking arena.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput.Run

open BurstRAM PrimedStackRAM Compression SourceTransport ShrinkRankSpace
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectPreimage_reject)

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : Run X T start m)
local notation "Z" => plan X start
local notation "A" => Shape.A (plan X start)
local notation "B" => Shape.B (plan X start)
local notation "S" => Fintype.card X.Base * 2^(packingLaneBits a g)
local notation "sh" => placementBank X T start
local notation "p" => Shape.classifyBank (plan X start) T (placementBank X T start)
local notation "q" => Shape.collectBank (plan X start) w
local notation "K" => Shape.gatheredTable (plan X start) w T

private theorem scanned {C : Type*} {P : BurstRAM.Program w C} {fuel : ℕ}
    (step : ∀ m i rep, execute P fuel (P.start i) m [] = some rep → rep.result = some (i+1))
    (m : Memory w) (first count : ℕ) (rs : List (Report w))
    (run : runSegment P fuel (some (first : Word w)) m (List.replicate count []) = some rs) :
    StageFrame.Scanned first (first+count) rs := by
  induction count generalizing first rs m with
  | zero => change some [] = some rs at run; cases Option.some.inj run; exact .done _
  | succ n ih =>
    rw [List.replicate_succ,runSegment] at run
    cases hx : execute P fuel (P.start (first : Word w)) m [] with
    | none => rw [hx] at run; contradiction
    | some rep =>
      have inc := step m (first : Word w) rep hx
      rw [show (first : Word w)+1 = ((first+1 : ℕ) : Word w) by simp] at inc
      simp only [hx,inc,Option.map_eq_some_iff] at run
      obtain ⟨tail,rt,rfl⟩ := run
      exact .next (by omega) inc ((show first+1+n = first+(n+1) by omega) ▸ ih _ _ tail rt)

private theorem next_of {C : Type*} {P : BurstRAM.Program w C} {fuel : ℕ} {m : Memory w} {i : Word w}
    {rep : Report w} {es : List (Event w)}
    (native : execute P fuel (P.start i) m [] = some ⟨es,some (i+1)⟩)
    (actual : execute P fuel (P.start i) m [] = some rep) : rep.result = some (i+1) :=
  congrArg Report.result (Option.some.inj (actual.symm.trans native))

set_option maxHeartbeats 1500000 in
private theorem six_ordinals :
    StageFrame.Scanned 0 S r.sites ∧ StageFrame.Scanned 0 (2*B) r.clear ∧ StageFrame.Scanned 0 A r.classify ∧
      StageFrame.Scanned 0 A r.append ∧ StageFrame.Scanned 0 A r.gather ∧ StageFrame.Scanned 0 A r.rank := by
  have at_zero {C : Type} {P : BurstRAM.Program w C} {fuel n : ℕ} {mem : Memory w} {rs : List (Report w)}
      (run : runSegment P fuel (some 0) mem (List.replicate n []) = some rs)
      (step : ∀ m i rep, execute P fuel (P.start i) m [] = some rep → rep.result = some (i+1)) : StageFrame.Scanned 0 n rs := by
    simpa only [Nat.zero_add] using scanned step mem 0 n rs run
  refine ⟨at_zero r.positions (fun mem i _ ↦ next_of (ShrinkRAM.visit_native sh mem i)),
    at_zero r.ranking.clear (fun mem i _ ↦ next_of (SliceRAM.clearVisit_native (q 3) i mem)),
    at_zero r.ranking.ranked.classify (fun mem i _ ↦ next_of (BundleRAM.visit_native p mem i)),
    at_zero r.ranking.ranked.append ?_,
    at_zero r.ranking.ranked.gather (fun mem i _ ↦ next_of (BundleGather.Fixed.native (BundleGather.Fixed.parameters K) mem i)),
    at_zero r.ranking.ranked.rank.executed ?_⟩
  · intro mem i rep run
    by_cases h : i < q 0 ∧ ownerAt q mem i < q 2 ∧ mem (countAt q (ownerAt q mem i)).val < q 4
    · exact next_of (collectPreimage_native q mem i h.1 h.2.1 h.2.2) run
    · rw [collectPreimage_reject q mem i h] at run; contradiction
  · intro mem i rep run
    obtain ⟨_,hn,_,_,_⟩ := PortRankRAM.run_one (BundleGather.rankPublic q (p 10) (Fin.ofNat _ (Z).gathered) (Fin.ofNat _ (Z).ranks)) mem i (Z).Q
    exact next_of hn run

/-- Each of the first six bundle segments is ready for source transport and
has the complete sequence of native successor cursors. -/
theorem preparation_footprints_oai (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) (room : stop X start < 2^w) :
    let checked := fun n (rs : List (Report w)) ↦ StageFrame.Scanned 0 n rs ∧
      LogAccess (fun z ↦ lo ≤ z ∧ z < stop X start) (fun z ↦ start ≤ z ∧ z < stop X start) rs
    checked S r.sites ∧ checked (2*B) r.clear ∧ checked A r.classify ∧ checked A r.append ∧
      checked A r.gather ∧ checked A r.rank := by
  intro checked
  obtain ⟨s,c,k,l,g,rk⟩ := r.six_ordinals
  have lowStart : lo ≤ start := (low 0).trans ((Nat.le_add_right ..).trans (r.greedy.old 0))
  obtain ⟨h₁,h₂,_,h₄⟩ := range_bounds X start
  have chain : rankBase X start ≤ (Z).key ∧ (Z).key ≤ (Z).counts ∧ (Z).counts ≤ (Z).ids ∧
      (Z).ids ≤ (Z).gathered ∧ (Z).gathered ≤ (Z).ranks ∧ (Z).ranks ≤ widthBase X start := by
    refine ⟨Nat.le_add_right ..,?_,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..⟩
    change rankBase X start+A ≤ rankBase X start+2*A; omega
  obtain ⟨hk,hc,hi,hg,hr,hw⟩ := chain
  refine ⟨⟨s,(r.placement_access lo low room).mono ?_ ?_⟩,⟨c,(r.clear_access room).mono ?_ ?_⟩,
    ⟨k,(r.classify_access lo low room).mono ?_ ?_⟩,⟨l,(r.append_access room).mono ?_ ?_⟩,
    ⟨g,(r.gather_access room).mono ?_ ?_⟩,⟨rk,(r.rank_access room).mono ?_ ?_⟩⟩
  all_goals first | exact fun _ h ↦ h.elim | (rintro z ⟨a,b⟩; exact ⟨by omega,by omega⟩)

end CompressorRecords.ShrinkInput.Run

end VPVNP
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run.preparation_footprints_oai := @OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run.preparation_footprints_oai
