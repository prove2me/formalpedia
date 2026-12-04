-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair.visit_native
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:19:38.625633+00:00
-- url     : https://prove2.me/submissions/c8dfc650-9cd7-4086-93fe-0b82d7d00beb

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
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
import Mathlib.Order.Interval.Finset.Fin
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Definitions.hex_78.hex_47.Def_OAIQ684E008

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePairVisit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Indexed RAM visits for the interval scan

The persistent word enumerates the Cartesian product in source-major order.
One call reads both fields from the external start and width arrays. It stores
the two offsets and length of a nonempty copy in the pair's three-word slot.
For an empty copy it writes zero in the length cell, even when the slot
initially contains arbitrary words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM.IndexedPair

open BurstRAM BurstRAM.PrivateRAM Compression.PackingData

variable {w : ℕ}

set_option maxRecDepth 4096 in
private theorem execute_reads (p : Fin 6 → Word w) (k : Word w) (m : Memory w) (fuel : ℕ) :
    let M := table.instantiate w p
    execute M.program (fuel + 24) (M.program.start k) m [] =
      (execute M.program fuel ⟨0, k, registers p k m, fun _ => 0⟩ m []).map
        (fun r => ⟨reads p k m ++ r.events, r.result⟩) := by
  simp (config := { decide := true }) [execute, Machine.program, table, Template.instantiate,
    Instr.run, Instr.resize, Config.put, BinaryOp.eval, Report.prepend, Function.comp_def,
    reads, oldIndex, newIndex]
  congr 4
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 600000 in
private theorem execute_stores (p : Fin 6 → Word w) (k : Word w) (m : Memory w)
    (rs : Fin 15 → Word w) (h₁ : rs 12 = rs 11 + 1) (h₂ : rs 13 = rs 11 + 1 + 1) :
    let M := table.instantiate w p
    let lo := if rs 0 < rs 2 then rs 2 else rs 0
    let e₁ := rs 0 + rs 1
    let e₂ := rs 2 + rs 3
    execute M.program 14 ⟨0, k, rs, fun _ => 0⟩ m [] =
      some ⟨wordStores (rs 11) (rs 0) (rs 2) lo (if e₁ < e₂ then e₁ else e₂), some (rs 14)⟩ := by
  dsimp only
  by_cases hl : rs 0 < rs 2 <;> by_cases hh : rs 0 + rs 1 < rs 2 + rs 3 <;>
    simp only [wordStores, hl, hh, ↓reduceIte]
  all_goals
    split <;> rename_i hc <;>
    simp (config := { decide := true }) [table, Template.instantiate, Machine.program,
      execute, Instr.resize, Instr.run, Config.put, BinaryOp.eval, Function.update,
      hl, hh, hc, h₁, h₂, Report.prepend]

private theorem stores_exact (a s ns t nt : Word w)
    (hs : s.val + ns.val < 2^w) (ht : t.val + nt.val < 2^w) :
    let lo := if s < t then t else s
    let hi := if s + ns < t + nt then s + ns else t + nt
    wordStores a s t lo hi = stores a (copySlice s.val ns.val t.val nt.val) := by
  intro lo hi
  have hlo : lo.val = max s.val t.val := by
    by_cases h : s < t
    · simp [lo, h, max_eq_right (Fin.le_iff_val_le_val.mp h.le)]
    · simp [lo, h, max_eq_left (Fin.le_iff_val_le_val.mp (le_of_not_gt h))]
  have hsum₁ : (s + ns).val = s.val + ns.val := Nat.mod_eq_of_lt hs
  have hsum₂ : (t + nt).val = t.val + nt.val := Nat.mod_eq_of_lt ht
  have hhi : hi.val = min (s.val + ns.val) (t.val + nt.val) := by
    rw [← hsum₁, ← hsum₂]
    by_cases h : s + ns < t + nt
    · simp [hi, h, min_eq_left (Fin.le_iff_val_le_val.mp h.le)]
    · simp [hi, h, min_eq_right (Fin.le_iff_val_le_val.mp (le_of_not_gt h))]
  have hlen : (copySlice s.val ns.val t.val nt.val).length = hi.val - lo.val := by
    simp [copySlice, hhi, hlo]
  by_cases h : lo < hi
  · have hsle : s ≤ lo := Fin.le_iff_val_le_val.mpr (hlo ▸ le_max_left ..)
    have htle : t ≤ lo := Fin.le_iff_val_le_val.mpr (hlo ▸ le_max_right ..)
    have offset (x : Word w) (hle : x ≤ lo) :
        lo - x = Fin.ofNat _ (lo.val - x.val) := by
      apply Fin.ext
      rw [Fin.sub_val_of_le hle, Fin.val_ofNat, Nat.mod_eq_of_lt (by have := lo.isLt; omega)]
    have len : hi - lo = Fin.ofNat _ (hi.val - lo.val) := by
      apply Fin.ext
      rw [Fin.sub_val_of_le h.le, Fin.val_ofNat, Nat.mod_eq_of_lt (by have := hi.isLt; omega)]
    have hn : (copySlice s.val ns.val t.val nt.val).length ≠ 0 :=
      hlen ▸ Nat.sub_ne_zero_of_lt (Fin.lt_def.mp h)
    simp only [wordStores, stores, h, hn, ↓reduceIte, offset s hsle, offset t htle, len]
    rw [hhi, hlo]
    rfl
  · simp [wordStores, stores, h, hlen, Nat.sub_eq_zero_of_le (le_of_not_gt h)]

/-- A reset call computes the interval intersection and returns the next
pair identifier. The two endpoint bounds suffice for correct word arithmetic. -/
theorem visit_native_oai (p : Fin 6 → Word w) (k : Word w) (m : Memory w)
    (hs : (m (p 1 + oldIndex p k).val).val + (m (p 2 + oldIndex p k).val).val < 2^w)
    (ht : (m (p 3 + newIndex p k).val).val + (m (p 4 + newIndex p k).val).val < 2^w) :
    let M := table.instantiate w p
    execute M.program 38 (M.program.start k) m [] = some (report p k m (slice p k m)) := by
  dsimp only
  let r := registers p k m
  rw [execute_reads p k m 14, execute_stores p k m _ rfl rfl,
    stores_exact (r 11) (r 0) (r 1) (r 2) (r 3) hs ht]
  rfl

end CompressorRecords.SliceRAM.IndexedPair

end VPVNP
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair.visit_native_oai := @OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair.visit_native_oai
