-- Prove2me | solution 1 for V7.infiniteWorstCaseExpectedHittingTime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:20:07.798979+00:00
-- url     : https://prove2.me/submissions/809766d5-d715-4b99-8c7a-7beed1a67a39

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
import Theorems.hex_81.hex_3e.Thm_V7_Stage7StrictRandomizedExpected_allHorizonDisplacementBound_measurable
import Theorems.hex_c2.hex_2a.Thm_V7_Stage7StrictRandomizedExpected_allHorizonDisplacementBound_lt_iff
import Theorems.hex_3c.hex_81.Thm_V7_Stage7StrictRandomizedExpected_allHorizonBoundedEvent_measurable
import Theorems.hex_2c.hex_ef.Thm_V7_Stage7StrictRandomizedExpected_no_success_before_of_allHorizonBound
import Theorems.hex_da.hex_70.Thm_V7_Stage7StrictRandomizedExpected_strictHittingTime_measurable
import Theorems.hex_4c.hex_8a.Thm_V7_Stage7StrictRandomizedExpected_hittingTime_gt_of_no_success_before
import Theorems.hex_80.hex_1e.Thm_V7_Stage7StrictRandomizedExpected_strictHardInstance_normalized
import Theorems.hex_95.hex_13.Thm_V7_Stage7StrictRandomizedExpected_lintegral_lower_bound_of_tail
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
import Theorems.hex_0c.hex_74.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_runConsistent
import Theorems.hex_a2.hex_68.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_take
import Theorems.hex_1c.hex_fb.Thm_V7_Stage7StrictRandomizedExpected_exists_deterministic_threshold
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
open MeasureTheory
open V7
open Stage6StrictDeterministic Stage7StrictRandomizedExpected
namespace V7
theorem _root_.solution :
    InfiniteWorstCaseExpectedHittingTimeStatement := by
  intro p eps hp heps Ω _ μ _ method x0 hmethod
  have heqeps : ∀ ω, (method ω).eps = eps := fun ω => (hmethod ω).1
  have hx0 : ∀ ω, (method ω).x0 = x0 := fun ω => (hmethod ω).2
  rw [sSup_eq_top]
  intro b hb
  obtain ⟨k, hbk⟩ := ENNReal.exists_nat_gt (ne_of_lt hb)
  let N : ℕ := 2 * k
  let B : Ω → ℝ := allHorizonDisplacementBound method x0 eps N
  have hB : Measurable B := allHorizonDisplacementBound_measurable method x0 eps N
  obtain ⟨H, hH, hmass⟩ := exists_deterministic_threshold μ B hB
    (delta := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let oracle := hardOracle eps x0 H
  let traces : Ω → ℕ → StrictTranscript := fun ω n => causalTrace method x0 oracle n ω
  let T : Ω → ENNReal := fun ω => strictHittingTime (method ω) oracle (traces ω)
  let good : Set Ω := {ω |
    (∀ obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω,
      obs.point 0 - x0 0 < H) ∧
    ∀ m ≤ N,
      (method ω).output m
        (causalTrace method x0 (strictAffineOracle eps x0) m ω) 0 - x0 0 < H}
  have hgood : MeasurableSet good :=
    allHorizonBoundedEvent_measurable method x0 eps N hH
  have hmassGood : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ good := by
    have hset : {ω | B ω < H} = good := by
      ext ω
      exact allHorizonDisplacementBound_lt_iff method x0 eps N ω hH
    have hm := hmass
    rw [hset] at hm
    norm_num at hm ⊢
    exact hm
  have hT : Measurable T := by
    dsimp [T, oracle, traces]
    exact strictHittingTime_measurable method x0 eps H heqeps
  let tail : Set Ω := {ω | (N : ENNReal) < T ω}
  have htail : MeasurableSet tail := hT measurableSet_Ioi
  have hgood_tail : good ⊆ tail := by
    intro ω hω
    have hfail := no_success_before_of_allHorizonBound method x0 eps H heps heqeps hx0 N ω hω
    exact hittingTime_gt_of_no_success_before (method ω) oracle (traces ω) N
      (by simpa [oracle, traces] using hfail)
  have htailmass : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ tail :=
    hmassGood.trans (measure_mono hgood_tail)
  let E : ENNReal := ∫⁻ ω, T ω ∂μ
  have hEtail : (N : ENNReal) * μ tail ≤ E := by
    apply lintegral_lower_bound_of_tail μ T htail
    intro ω hω
    exact (le_of_lt hω)
  have hkE : (k : ENNReal) ≤ E := by
    calc
      (k : ENNReal) = (N : ENNReal) * ENNReal.ofReal (1 / 2 : ℝ) := by
        have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ENNReal)⁻¹ := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
          norm_num
        rw [hhalf]
        norm_num [N, mul_assoc, mul_comm, mul_left_comm]
        rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        simp
      _ ≤ (N : ENNReal) * μ tail := mul_le_mul' le_rfl htailmass
      _ ≤ E := hEtail
  refine ⟨E, ?_, hbk.trans_le hkE⟩
  refine ⟨(2 * eps) / H, 2 * H, oracle, hardMinimizer x0 H, traces,
    strictHardInstance_normalized heps hH, ?_, ?_, hT, rfl⟩
  · intro ω n
    exact ⟨causalTrace_length method x0 oracle n ω,
      causalTrace_runConsistent method x0 oracle hx0 n ω⟩
  · intro ω n
    exact (causalTrace_take method x0 oracle (Nat.le_succ n) ω).symm
end V7
