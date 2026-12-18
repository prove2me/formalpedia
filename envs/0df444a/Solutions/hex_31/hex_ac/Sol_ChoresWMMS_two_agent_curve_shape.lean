-- Prove2me | solution 1 for ChoresWMMS.two_agent_curve_shape
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:32:18.217708+00:00
-- url     : https://prove2.me/submissions/19bf8ec8-8fbd-4508-88b0-56627085735c

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

open Filter Topology

namespace ChoresWMMS.TAC

lemma s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s5b : (2.236 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.237 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
lemma s2b : (1.414 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
lemma s3b : (1.732 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.733 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

end ChoresWMMS.TAC

open ChoresWMMS ChoresWMMS.TAC in
theorem solution :
    twoAgentFormula 1 = 1 ∧
    (∀ α : ℝ, 1 < α → 1 < twoAgentFormula α) ∧
    (1 / 2 + (Real.sqrt 5 + 1) / 2 / 2 = 1 + 1 / (2 * ((Real.sqrt 5 + 1) / 2)) ∧
      twoAgentFormula ((Real.sqrt 5 + 1) / 2) = (Real.sqrt 5 + 3) / 4) ∧
    (1 + 1 / (2 * (Real.sqrt 2 + 1)) = (Real.sqrt 2 + 1) / 2 ∧
      twoAgentFormula (Real.sqrt 2 + 1) = (Real.sqrt 2 + 1) / 2) ∧
    ((Real.sqrt 3 + 1) / 2 = 1 + 1 / (Real.sqrt 3 + 1) ∧
      twoAgentFormula (Real.sqrt 3 + 1) = (Real.sqrt 3 + 1) / 2) ∧
    (∀ α : ℝ, 1 ≤ α → twoAgentFormula α ≤ (Real.sqrt 3 + 1) / 2) ∧
    Tendsto twoAgentFormula atTop (𝓝 1) := by
  have h5 := s5; have h2 := s2; have h3 := s3
  have b5 := s5b; have b2 := s2b; have b3 := s3b
  have eq1 : 1 / 2 + (Real.sqrt 5 + 1) / 2 / 2 = 1 + 1 / (2 * ((Real.sqrt 5 + 1) / 2)) := by
    have : Real.sqrt 5 + 1 ≠ 0 := by linarith
    field_simp
    nlinarith
  have eq2 : 1 + 1 / (2 * (Real.sqrt 2 + 1)) = (Real.sqrt 2 + 1) / 2 := by
    have : Real.sqrt 2 + 1 ≠ 0 := by linarith
    field_simp
    nlinarith
  have eq3 : (Real.sqrt 3 + 1) / 2 = 1 + 1 / (Real.sqrt 3 + 1) := by
    have : Real.sqrt 3 + 1 ≠ 0 := by linarith
    field_simp
    nlinarith
  refine ⟨?_, ?_, ⟨eq1, ?_⟩, ⟨eq2, ?_⟩, ⟨eq3, ?_⟩, ?_, ?_⟩
  · unfold twoAgentFormula
    rw [if_pos (by linarith)]; norm_num
  · intro α hα
    unfold twoAgentFormula
    split_ifs with g1 g2 g3
    · linarith
    · have : 0 < 1 / (2 * α) := by positivity
      linarith
    · linarith
    · have : 0 < 1 / α := by positivity
      linarith
  · unfold twoAgentFormula
    rw [if_neg (lt_irrefl _), if_pos (by linarith), ← eq1]
    ring
  · unfold twoAgentFormula
    rw [if_neg (by linarith), if_neg (lt_irrefl _), if_pos (by linarith)]
  · unfold twoAgentFormula
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (lt_irrefl _), ← eq3]
  · intro α hα
    unfold twoAgentFormula
    split_ifs with g1 g2 g3
    · linarith
    · have hpos : 0 < α := by linarith
      have : 1 / (2 * α) ≤ 1 / 2 / 1.618 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    · linarith
    · push Not at g3
      have : 1 / α ≤ 1 / (Real.sqrt 3 + 1) :=
        one_div_le_one_div_of_le (by linarith) g3
      linarith
  · have hl : Tendsto (fun α : ℝ => 1 + 1 / α) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
      rw [add_zero] at this
      simpa [one_div] using this
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (Real.sqrt 3 + 1)] with α hα
    unfold twoAgentFormula
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
