-- Prove2me | solution 1 for AutobidInapprox.clause_msafe
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:59:41.41547+00:00
-- url     : https://prove2.me/submissions/326c305e-5a83-4154-951f-ce92eb4fb0e4

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

namespace CMS

def I (ε M : ℝ) : Instance (Fin 3) (Fin 2) :=
  Instance.mk (fun i j => ![![1 + ε, (1 + ε) / M], ![0, 1], ![1 / M, 0]] i j) M (fun _ => 0)
    (fun _ _ => 0)

lemma v00 (ε M : ℝ) : (I ε M).val 0 0 = 1 + ε := rfl
lemma v01 (ε M : ℝ) : (I ε M).val 0 1 = (1 + ε) / M := rfl
lemma v10 (ε M : ℝ) : (I ε M).val 1 0 = 0 := rfl
lemma v11 (ε M : ℝ) : (I ε M).val 1 1 = 1 := rfl
lemma v20 (ε M : ℝ) : (I ε M).val 2 0 = 1 / M := rfl
lemma v21 (ε M : ℝ) : (I ε M).val 2 1 = 0 := rfl
lemma IM (ε M : ℝ) : (I ε M).M = M := rfl

lemma others (i' : Fin 3) (h : i' ≠ 0) : i' = 1 ∨ i' = 2 := by
  fin_cases i' <;> simp_all

/-- Every `m_i ∈ [1, M/(1+ε))` gives a pacing dominated interval. -/
lemma dom_of_lt (ε M mi : ℝ) (hε : 0 < ε) (hM : 1 + ε < M) (hmi : mi < M / (1 + ε)) :
    (I ε M).PacingDominated 0 mi := by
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
    rcases others i' hi' with rfl | rfl
    · rw [v10, v00]; simp; linarith
    · have := hmo 2 (by decide)
      rw [v20, v00]
      rw [IM] at this
      have : mo 2 * (1 / M) ≤ 1 := by
        rw [mul_one_div, div_le_one hM0]; exact this.2
      linarith
  · -- incumbent clause item: the hypothesis is impossible
    exfalso
    have h1 := hj 1 (by decide)
    have hmo1 := (hmo 1 (by decide)).1
    rw [v11, v01] at h1
    have : (mi + M / (1 + ε)) / 2 * ((1 + ε) / M) < 1 := by
      have := mul_lt_mul_of_pos_right hm'L (div_pos h1e hM0)
      have e : M / (1 + ε) * ((1 + ε) / M) = 1 := by field_simp
      linarith
    nlinarith

/-- No `m_i ≥ M/(1+ε)` gives a pacing dominated interval. -/
lemma lt_of_dom (ε M mi : ℝ) (hε : 0 < ε) (hM : 1 + ε < M) (hd : (I ε M).PacingDominated 0 mi) :
    mi < M / (1 + ε) := by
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
    rcases others i' hi' with rfl | rfl
    · simp only [v11, v01]; linarith
    · simp only [v21, v01]; simp; positivity) 1 (by decide)
  simp only [v11, v01] at this
  have : (1 + ε) / M < 1 := by rw [div_lt_one hM0]; exact hM
  linarith

lemma set_eq (ε M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M) :
    {mi | 1 ≤ mi ∧ (I ε M).PacingDominated 0 mi} = Set.Ico 1 (M / (1 + ε)) := by
  ext mi
  constructor
  · rintro ⟨h1, hd⟩; exact ⟨h1, lt_of_dom ε M mi hε hM hd⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, dom_of_lt ε M mi hε hM h2⟩

end CMS

theorem solution (ε μ M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M) :
    (Instance.mk (fun i j => ![![1 + ε, (1 + ε) / M], ![0, 1], ![1 / M, 0]] i j) M (fun _ => 0)
        (fun _ _ => 0) : Instance (Fin 3) (Fin 2)).msafe μ 0 = (1 - μ) * (M / (1 + ε)) ∧
    (Instance.mk (fun i j => ![![1 + ε, (1 + ε) / M], ![0, 1], ![1 / M, 0]] i j) M (fun _ => 0)
        (fun _ _ => 0) : Instance (Fin 3) (Fin 2)).msafe μ 0 * ((1 + ε) / M) = 1 - μ := by
  have hM0 : 0 < M := by linarith
  have h1e : 0 < 1 + ε := by linarith
  have hL : 1 < M / (1 + ε) := by rw [one_lt_div h1e]; exact hM
  have key : (CMS.I ε M).msafe μ 0 = (1 - μ) * (M / (1 + ε)) := by
    unfold Instance.msafe
    rw [CMS.set_eq ε M hε hM, csSup_Ico hL]
  refine ⟨key, ?_⟩
  change (CMS.I ε M).msafe μ 0 * ((1 + ε) / M) = 1 - μ
  rw [key]; field_simp
