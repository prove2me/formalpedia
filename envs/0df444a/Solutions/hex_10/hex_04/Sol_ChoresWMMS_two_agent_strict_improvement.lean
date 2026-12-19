-- Prove2me | solution 1 for ChoresWMMS.two_agent_strict_improvement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:17:28.654139+00:00
-- url     : https://prove2.me/submissions/61430d1f-8c3b-48bd-95f2-f66aa8e89479

import Theorems.hex_05.hex_cb.Thm_ChoresWMMS_lemma_4

open ChoresWMMS Finset

theorem solution (α : ℝ) (hα : 1 ≤ α) (hne : α ≠ Real.sqrt 3 + 1) :
    twoAgentFormula α < (Real.sqrt 3 + 1) / 2 ∧
    ∀ {M : Type} [Fintype M] [DecidableEq M] (I : ChoresWMMS.Instance (Fin 2) M), I.Valid →
      I.w 0 = α * I.w 1 →
      ∃ ρ : ℝ, ρ < (Real.sqrt 3 + 1) / 2 ∧ ∃ A : M → Fin 2, IsApproxWMMS I ρ A := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have s5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have s2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h35 : Real.sqrt 3 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h53 : Real.sqrt 5 ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h5le : Real.sqrt 5 + 1 ≤ 2 * Real.sqrt 3 := by
    by_contra hc
    rw [not_le] at hc
    have := mul_self_lt_mul_self (by positivity) hc
    nlinarith
  have hf : twoAgentFormula α < (Real.sqrt 3 + 1) / 2 := by
    unfold twoAgentFormula
    split_ifs with c1 c2 c3
    · nlinarith
    · -- φ ≤ α: 1/(2α) < (√3-1)/2
      have hα' : (Real.sqrt 5 + 1) / 2 ≤ α := not_lt.mp c1
      have hαpos : 0 < α := by linarith
      rw [show 1 + 1 / (2 * α) = 1 + 1 / 2 * (1 / α) by field_simp]
      have : 1 / α < Real.sqrt 3 - 1 := by
        rw [div_lt_iff₀ hαpos]
        nlinarith
      linarith
    · linarith
    · have hα' : Real.sqrt 3 + 1 < α := lt_of_le_of_ne (not_lt.mp c3) (Ne.symm hne)
      have hpos : 0 < Real.sqrt 3 + 1 := by positivity
      have : 1 / α < 1 / (Real.sqrt 3 + 1) := one_div_lt_one_div_of_lt hpos hα'
      have hinv : 1 / (Real.sqrt 3 + 1) = (Real.sqrt 3 - 1) / 2 := by
        field_simp; nlinarith
      linarith
  refine ⟨hf, fun I hI hw => ⟨twoAgentFormula α, hf, lemma_4 α hα I hI hw⟩⟩
