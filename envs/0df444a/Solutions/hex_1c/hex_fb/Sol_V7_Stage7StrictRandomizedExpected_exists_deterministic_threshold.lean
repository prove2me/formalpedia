-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.exists_deterministic_threshold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:34:43.688172+00:00
-- url     : https://prove2.me/submissions/cb540393-8b47-4950-9b47-d84c324d6741

import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
import Theorems.hex_e8.hex_13.Thm_V7_Stage6StrictDeterministic_scalarPairingCLM_apply
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.hardMinimizer_apply
attribute [local simp] V7.Stage6StrictDeterministic.scalarPairingCLM_apply
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil



set_option autoImplicit true
open MeasureTheory Filter
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Ω → ℝ) (hM : Measurable M) {delta : ℝ}
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    ∃ H : ℝ, 0 < H ∧
      ENNReal.ofReal (1 - delta) ≤ μ {ω | M ω < H} := by
  let S : ℕ → Set Ω := fun n => {ω | M ω < ((n + 1 : ℕ) : ℝ)}
  have hSmeas : ∀ n, MeasurableSet (S n) := fun n => hM measurableSet_Iio
  have hSmono : Monotone S := by
    intro m n hmn ω hω
    change M ω < ((m + 1 : ℕ) : ℝ) at hω
    change M ω < ((n + 1 : ℕ) : ℝ)
    exact lt_of_lt_of_le hω (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hUnion : (⋃ n, S n) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (M ω)
    exact ⟨n, hn.trans_le (by exact_mod_cast Nat.le_add_right n 1)⟩
  have hlim : Tendsto (fun n => μ (S n)) atTop (nhds 1) := by
    convert tendsto_measure_iUnion_atTop (μ := μ) hSmono using 1 <;>
      simp [Function.comp_def, hUnion]
  have htarget : ENNReal.ofReal (1 - delta) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    linarith
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).1 _ htarget).exists
  refine ⟨((n + 1 : ℕ) : ℝ), ?_, ?_⟩
  · exact_mod_cast Nat.succ_pos n
  · simpa [S] using hn.le
end V7.Stage7StrictRandomizedExpected
