-- Prove2me | solution 1 for AutobidInapprox.clause_msafe_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:23:02.39278+00:00
-- url     : https://prove2.me/submissions/4730872e-af9e-4d7c-8ba9-1c742c332025

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical
open AutobidInapprox

namespace CMG

variable (k : ℕ) (ε M : ℝ)

lemma one_ne : (1 : Fin (k + 2)) ≠ 0 := by simp [Fin.ext_iff]

lemma vC0 : (clauseGadget k ε M).val 0 0 = 1 + ε := by simp [clauseGadget]
lemma vC1 : (clauseGadget k ε M).val 0 1 = (1 + ε) / M := by simp [clauseGadget]
lemma vI0 : (clauseGadget k ε M).val 1 0 = 0 := by simp [clauseGadget, one_ne k]
lemma vI1 : (clauseGadget k ε M).val 1 1 = 1 := by simp [clauseGadget, one_ne k]
lemma vL0 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 0 = 1 / M := by simp [clauseGadget, h0, h1]
lemma vL1 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 1 = 0 := by simp [clauseGadget, h0, h1]
lemma IM : (clauseGadget k ε M).M = M := rfl

lemma dom_of_lt (mi : ℝ) (hε : 0 < ε) (hM : 1 + ε < M) (hmi : mi < M / (1 + ε)) :
    (clauseGadget k ε M).PacingDominated 0 mi := by
  have hM0 : 0 < M := by linarith
  have h1e : 0 < 1 + ε := by linarith
  have hLM : M / (1 + ε) ≤ M := div_le_self hM0.le (by linarith)
  refine ⟨(mi + M / (1 + ε)) / 2, by linarith, ?_, ?_⟩
  · rw [IM]; linarith
  intro mo hmo j hj i' hi'
  have hm'L : (mi + M / (1 + ε)) / 2 < M / (1 + ε) := by linarith
  have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj01 with rfl | rfl
  · -- clause item: every other bid is below `1 + ε`
    rw [vC0]
    by_cases h1 : i' = 1
    · subst h1; rw [vI0]; linarith
    · have := hmo i' hi'
      rw [IM] at this
      rw [vL0 k ε M i' hi' h1]
      have : mo i' * (1 / M) ≤ 1 := by
        rw [mul_one_div, div_le_one hM0]; exact this.2
      linarith
  · -- incumbent clause item: the hypothesis is impossible
    exfalso
    have h1 := hj 1 (one_ne k)
    have hmo1 := (hmo 1 (one_ne k)).1
    rw [vI1, vC1] at h1
    have : (mi + M / (1 + ε)) / 2 * ((1 + ε) / M) < 1 := by
      have := mul_lt_mul_of_pos_right hm'L (div_pos h1e hM0)
      have e : M / (1 + ε) * ((1 + ε) / M) = 1 := by field_simp
      linarith
    nlinarith

lemma lt_of_dom (mi : ℝ) (hε : 0 < ε) (hM : 1 + ε < M)
    (hd : (clauseGadget k ε M).PacingDominated 0 mi) : mi < M / (1 + ε) := by
  have hM0 : 0 < M := by linarith
  have h1e : 0 < 1 + ε := by linarith
  obtain ⟨m', hm', hm'M, h⟩ := hd
  by_contra hge
  push Not at hge
  have hm'pos : 0 < m' := by
    have : 0 < M / (1 + ε) := div_pos hM0 h1e
    linarith
  have hge' : 1 ≤ m' * ((1 + ε) / M) := by
    have := mul_le_mul_of_nonneg_right (le_trans hge hm'.le) (div_pos h1e hM0).le
    have e : M / (1 + ε) * ((1 + ε) / M) = 1 := by field_simp
    linarith
  have := h (fun _ => 1) (fun i' _ => ⟨le_rfl, by rw [IM]; linarith⟩) 1 (fun i' hi' => by
    by_cases h1 : i' = 1
    · subst h1; rw [vI1, vC1]; linarith
    · rw [vL1 k ε M i' hi' h1, vC1]; simp; positivity) 1 (one_ne k)
  rw [vI1, vC1] at this
  have : (1 + ε) / M < 1 := by rw [div_lt_one hM0]; exact hM
  linarith

end CMG

theorem solution (k : ℕ) (ε μ M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M) :
    (clauseGadget k ε M).msafe μ 0 = (1 - μ) * (M / (1 + ε)) ∧
      (clauseGadget k ε M).msafe μ 0 * ((1 + ε) / M) = 1 - μ := by
  have hM0 : 0 < M := by linarith
  have h1e : 0 < 1 + ε := by linarith
  have hL : 1 < M / (1 + ε) := by rw [one_lt_div h1e]; exact hM
  have hset : {mi | 1 ≤ mi ∧ (clauseGadget k ε M).PacingDominated 0 mi} =
      Set.Ico 1 (M / (1 + ε)) := by
    ext mi
    constructor
    · rintro ⟨h1, hd⟩; exact ⟨h1, CMG.lt_of_dom k ε M mi hε hM hd⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, CMG.dom_of_lt k ε M mi hε hM h2⟩
  have key : (clauseGadget k ε M).msafe μ 0 = (1 - μ) * (M / (1 + ε)) := by
    unfold Instance.msafe
    rw [hset, csSup_Ico hL]
  refine ⟨key, ?_⟩
  rw [key]; field_simp
