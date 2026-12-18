-- Prove2me | solution 1 for PriorAgnosticAgg.fAlpha_compl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:50:02.910426+00:00
-- url     : https://prove2.me/submissions/5198bc3f-ee5d-44ba-b498-52515e844bb3

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

lemma fA_z0 (α x : ℝ) : fAlpha α x 0 = if 1 ≤ x then 1 / 2 else 0 := by
  unfold fAlpha
  by_cases h : 1 ≤ x
  · simp [h]
  · have : ¬ (1 ≤ x) := h
    simp [h, show ¬ ((x ≤ 0 ∧ (1:ℝ) ≤ 0)) by intro h'; linarith [h'.2]]

lemma fA_z1 (α x : ℝ) : fAlpha α x 1 = if x ≤ 0 then 1 / 2 else 1 := by
  unfold fAlpha
  by_cases h : x ≤ 0
  · simp [h]
  · simp [h, show ¬ (1 ≤ x ∧ (1:ℝ) ≤ 0) by intro h'; linarith [h'.2]]

lemma fA_x0 (α x : ℝ) : fAlpha α 0 x = if 1 ≤ x then 1 / 2 else 0 := by
  unfold fAlpha
  by_cases h : 1 ≤ x
  · simp [h]
  · simp [h, show ¬ ((1:ℝ) ≤ 0 ∧ x ≤ 0) by intro h'; linarith [h'.1]]

lemma fA_x1 (α x : ℝ) : fAlpha α 1 x = if x ≤ 0 then 1 / 2 else 1 := by
  unfold fAlpha
  by_cases h : x ≤ 0
  · simp [h]
  · simp [h, show ¬ ((1:ℝ) ≤ 0 ∧ 1 ≤ x) by intro h'; linarith [h'.1]]

lemma fA_inner (α x₁ x₂ : ℝ) (a0 : 0 < x₁) (a1 : x₁ < 1) (b0 : 0 < x₂) (b1 : x₂ < 1) :
    fAlpha α x₁ x₂ = 1 / (1 + ((1 - x₁) / x₁) ^ α * ((1 - x₂) / x₂) ^ α) := by
  unfold fAlpha
  rw [if_neg (by intro h; rcases h with h | h <;> linarith [h.1, h.2]),
    if_neg (by intro h; rcases h with h | h <;> linarith),
    if_neg (by intro h; rcases h with h | h <;> linarith)]

/-- `f_α` treats the two states symmetrically: relabelling `ω ↦ 1 − ω` reflects reports and forecast. -/
theorem fAlpha_compl (α : ℝ) {x₁ x₂ : ℝ} (h₁ : x₁ ∈ Set.Icc (0:ℝ) 1) (h₂ : x₂ ∈ Set.Icc (0:ℝ) 1) :
    fAlpha α (1 - x₁) (1 - x₂) = 1 - fAlpha α x₁ x₂ := by
  obtain ⟨a0, a1⟩ := h₁; obtain ⟨b0, b1⟩ := h₂
  rcases eq_or_lt_of_le a0 with ha | ha
  · subst ha; rw [sub_zero, fA_x1, fA_x0]
    split_ifs with c1 c2 c2 <;> norm_num <;> linarith
  rcases eq_or_lt_of_le a1 with ha' | ha'
  · subst ha'; rw [sub_self, fA_x0, fA_x1]
    split_ifs with c1 c2 c2 <;> norm_num <;> linarith
  rcases eq_or_lt_of_le b0 with hb | hb
  · subst hb; rw [sub_zero, fA_z1, fA_z0]
    split_ifs with c1 c2 c2 <;> norm_num <;> linarith
  rcases eq_or_lt_of_le b1 with hb' | hb'
  · subst hb'; rw [sub_self, fA_z0, fA_z1]
    split_ifs with c1 c2 c2 <;> norm_num <;> linarith
  rw [fA_inner α _ _ (by linarith) (by linarith) (by linarith) (by linarith),
    fA_inner α _ _ ha ha' hb hb']
  have e1 : (1 - (1 - x₁)) / (1 - x₁) = ((1 - x₁) / x₁)⁻¹ := by rw [inv_div]; ring_nf
  have e2 : (1 - (1 - x₂)) / (1 - x₂) = ((1 - x₂) / x₂)⁻¹ := by rw [inv_div]; ring_nf
  rw [e1, e2, Real.inv_rpow (div_nonneg (by linarith) (by linarith)),
    Real.inv_rpow (div_nonneg (by linarith) (by linarith))]
  have p1 : 0 < ((1 - x₁) / x₁) ^ α := Real.rpow_pos_of_pos (div_pos (by linarith) ha) _
  have p2 : 0 < ((1 - x₂) / x₂) ^ α := Real.rpow_pos_of_pos (div_pos (by linarith) hb) _
  field_simp
  ring

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α : ℝ) {x₁ x₂ : ℝ} (h₁ : x₁ ∈ Set.Icc (0:ℝ) 1) (h₂ : x₂ ∈ Set.Icc (0:ℝ) 1) :
    fAlpha α (1 - x₁) (1 - x₂) = 1 - fAlpha α x₁ x₂ :=
  fAlpha_compl α h₁ h₂
