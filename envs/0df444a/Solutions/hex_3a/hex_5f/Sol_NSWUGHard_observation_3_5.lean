-- Prove2me | solution 1 for NSWUGHard.observation_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:52:44.188519+00:00
-- url     : https://prove2.me/submissions/646d49bf-42d9-4ac6-8650-2cf4974712ff

import Mathlib
import Definitions.hex_77.hex_d7.Def_NSWUGHard_Eta
import Definitions.hex_f5.hex_24.Def_NSWUGHard_Balanced
import Definitions.hex_da.hex_f2.Def_NSWUGHard_Chi

noncomputable section
open Classical

namespace NSWUGHard.DT31

open NSWUGHard

def P (w : Fin 4 → Fin 3) : Prop := w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1

instance : DecidablePred P := fun w => by unfold P; infer_instance

lemma sum_eta (s : Finset (Fin 4 → Fin 3)) :
    ∑ w ∈ s, eta w = ((s.filter P).card : ℝ) / 9 := by
  unfold eta
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [div_eq_mul_one_div]
  have : s.filter (fun w : Fin 4 → Fin 3 => w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1) = s.filter P := by
    ext w; simp [P]
  rw [this]; ring

lemma card_pair : ∀ (i₁ i₂ : Fin 4), i₁ ≠ i₂ → ∀ (j₁ j₂ : Fin 3),
    ((Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i₁ = j₁ ∧ w i₂ = j₂)).filter P).card = 1 := by
  decide

lemma card_single : ∀ (i : Fin 4) (j : Fin 3),
    ((Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i = j)).filter P).card = 3 := by
  decide

lemma card_univ : ((Finset.univ : Finset (Fin 4 → Fin 3)).filter P).card = 9 := by decide

lemma card_zero :
    ((Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0)).filter P).card = 9 := by decide



lemma card_pair_all : ∀ (i₁ i₂ : Fin 4), i₁ ≠ i₂ → ∀ (j₁ j₂ : Fin 3),
    (Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i₁ = j₁ ∧ w i₂ = j₂)).card = 9 := by
  decide

lemma card_single_all : ∀ (i : Fin 4) (j : Fin 3),
    (Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i = j)).card = 27 := by
  decide

lemma sum_etaPrime (ε : ℝ) (s : Finset (Fin 4 → Fin 3)) :
    ∑ w ∈ s, etaPrime ε w = (1 - ε) * (((s.filter P).card : ℝ) / 9) + ε * ((s.card : ℝ) / 81) := by
  unfold etaPrime mu4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_eta]
  simp only [Finset.sum_const, nsmul_eq_mul]; ring

lemma eta_nonneg (w : Fin 4 → Fin 3) : 0 ≤ eta w := by unfold eta; split_ifs <;> norm_num



lemma chi_pos : ∀ y : Fin 4 → Fin 3, (0 < chi y ↔ ∃ t, y t = 0) := by
  intro y; unfold chi
  constructor
  · intro h
    by_cases h0 : y 0 = 0; · exact ⟨0, h0⟩
    by_cases h1 : y 1 = 0; · exact ⟨1, h1⟩
    by_cases h2 : y 2 = 0; · exact ⟨2, h2⟩
    by_cases h3 : y 3 = 0; · exact ⟨3, h3⟩
    simp [h0, h1, h2, h3] at h
  · rintro ⟨t, ht⟩
    fin_cases t <;> simp_all <;> split_ifs <;> omega

end NSWUGHard.DT31

open NSWUGHard NSWUGHard.DT31 in
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - ε ≤ ∑ y : Fin 4 → Fin 3, etaPrime ε y * (if 0 < chi y then 1 else 0) := by
  have : ∑ y : Fin 4 → Fin 3, etaPrime ε y * (if 0 < chi y then 1 else 0) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0), etaPrime ε w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : ∃ t, y t = 0
    · rw [if_pos ((chi_pos y).2 h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h ((chi_pos y).1 h')), if_neg h, mul_zero]
  rw [this, sum_etaPrime, card_zero]
  have : (0:ℝ) ≤ ε * (((Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0)).card : ℝ) / 81) := by
    positivity
  norm_num; linarith
