-- Prove2me | solution 1 for ProperEqExtensive.Sec3.lemma_3_6_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:26:12.011038+00:00
-- url     : https://prove2.me/submissions/d3c7cfc0-7f21-4721-b3b2-8ff163e0ddef

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

lemma wz_sum6 {d : ℕ} {ι : Type} [Fintype ι] (w : Fin d → ℤ) (s : ι → Fin (d + 1) → ℝ)
    (lam : ι → ℝ) : wz w (∑ j, lam j • s j) = ∑ j, lam j * wz w (s j) := by
  unfold wz
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

lemma wz_ge6 {d : ℕ} (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) (hv : v ∈ partX w) :
    -wnorm1 w ≤ wz w v := by
  obtain ⟨h0, _, hbox, _⟩ := hv
  unfold wz wnorm1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hb : |v i.succ| ≤ 1 := by have := hbox i; linarith
  have h1 : |(w i : ℝ) * v i.succ| ≤ |(w i : ℝ)| := by
    rw [abs_mul]; nlinarith [abs_nonneg (w i : ℝ), abs_nonneg (v i.succ)]
  have := neg_abs_le ((w i : ℝ) * v i.succ)
  linarith

lemma wz_bot6 {d : ℕ} (w : Fin d → ℤ) : wz w (Pi.single 0 1 : Fin (d + 1) → ℝ) = 0 := by
  unfold wz
  apply Finset.sum_eq_zero
  intro i _
  simp [Pi.single_apply, Fin.succ_ne_zero]

theorem lemma_3_6_core' {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (w : Fin d → ℤ)
    (s : ι → Fin (d + 1) → ℝ) (hs : ∀ j, s j ∈ partX w) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hsum : ∑ j, lam j = 1)
    (x : Fin (d + 1) → ℝ) (hx : x = ∑ j, lam j • s j) (b : ι) (hb : s b = Pi.single 0 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : ∀ j, j ≠ b → 1 ≤ wz w (s j) ∨ lam j ≤ ε * lam b) :
    1 - wz w x - 2 * x 0 ≤ -(1 - ε * Fintype.card ι * (1 + wnorm1 w)) * lam b := by
  set W := wnorm1 w with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h1 : 1 - wz w x = ∑ j, lam j * (1 - wz w (s j)) := by
    rw [hx, wz_sum6]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
  have hx0 : x 0 = ∑ j, lam j * s j 0 := by
    rw [hx]; simp [Finset.sum_apply]
  have hcomp : ∀ j, lam j * (1 - wz w (s j)) ≤
      (if j = b then lam b else 0) + ε * lam b * (1 + W) := by
    intro j
    have hge := wz_ge6 w (s j) (hs j)
    by_cases hj : j = b
    · subst hj
      rw [if_pos rfl, hb, wz_bot6]
      have : 0 ≤ ε * lam j * (1 + W) := by
        have := hlam j; positivity
      linarith
    · rw [if_neg hj, zero_add]
      rcases hsmall j hj with h | h
      · have : lam j * (1 - wz w (s j)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hlam j) (by linarith)
        have : 0 ≤ ε * lam b * (1 + W) := by
          have := hlam b; positivity
        linarith
      · have hA : 0 ≤ 1 - wz w (s j) := by
          obtain ⟨h0, _, _, h3⟩ := hs j; linarith
        calc lam j * (1 - wz w (s j)) ≤ (ε * lam b) * (1 - wz w (s j)) :=
              mul_le_mul_of_nonneg_right h hA
          _ ≤ ε * lam b * (1 + W) := by
              apply mul_le_mul_of_nonneg_left (by linarith)
              exact le_trans (hlam j) h
  have hsumle : 1 - wz w x ≤ lam b + Fintype.card ι * (ε * lam b * (1 + W)) := by
    rw [h1]
    calc ∑ j, lam j * (1 - wz w (s j))
        ≤ ∑ j, ((if j = b then lam b else 0) + ε * lam b * (1 + W)) :=
          Finset.sum_le_sum fun j _ => hcomp j
      _ = lam b + Fintype.card ι * (ε * lam b * (1 + W)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
  have ht : lam b ≤ x 0 := by
    rw [hx0]
    have hnn : ∀ j, 0 ≤ lam j * s j 0 := fun j => mul_nonneg (hlam j) (hs j).1
    have := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ b)
    rw [hb] at this
    simpa using this
  nlinarith

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (w : Fin d → ℤ)
    (s : ι → Fin (d + 1) → ℝ) (hs : ∀ j, s j ∈ partX w) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hsum : ∑ j, lam j = 1)
    (x : Fin (d + 1) → ℝ) (hx : x = ∑ j, lam j • s j) (b : ι) (hb : s b = Pi.single 0 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : ∀ j, j ≠ b → 1 ≤ wz w (s j) ∨ lam j ≤ ε * lam b) :
    1 - wz w x - 2 * x 0 ≤ -(1 - ε * Fintype.card ι * (1 + wnorm1 w)) * lam b :=
  ProperEqExtensive.Sec3.lemma_3_6_core' w s hs lam hlam hsum x hx b hb ε hε hsmall
