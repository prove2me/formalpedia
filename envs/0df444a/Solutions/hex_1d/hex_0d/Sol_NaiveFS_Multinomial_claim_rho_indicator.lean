-- Prove2me | solution 1 for NaiveFS.Multinomial.claim_rho_indicator
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:12:36.814809+00:00
-- url     : https://prove2.me/submissions/a3ec049a-c5aa-4e31-8558-87955c311f6a

import Mathlib
import Definitions.hex_fa.hex_d4.Def_NaiveFS_Multinomial_DualityGap

open NaiveFS.Multinomial

namespace NaiveFSRhoAux

noncomputable def Fz : (Fin 2 → ℝ) → EReal := fun p =>
  if ∀ j, 0 ≤ p j ∧ p j ≤ 1 then (if p 0 ≠ p 1 then 1 else 0) else ⊤

lemma pt (y x : Fin 2 → ℝ) :
    ((y 0 * x 0 + y 1 * x 1 : ℝ) : EReal) - Fz x ≤ conj Fz y := by
  unfold conj
  refine le_trans ?_ (le_iSup _ x)
  simp [Fin.sum_univ_two]

lemma conj_ge (y p : Fin 2 → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    ((p 0 * y 0 + p 1 * y 1 - |p 0 - p 1| : ℝ) : EReal) ≤ conj Fz y := by
  have h00 := pt y ![0, 0]
  have h11 := pt y ![1, 1]
  have h10 := pt y ![1, 0]
  have h01 := pt y ![0, 1]
  simp [Fz, Fin.forall_fin_two] at h00 h11 h10 h01
  have e10 : ((y 0 : ℝ) : EReal) - 1 = ((y 0 - 1 : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.coe_one]
  have e01 : ((y 1 : ℝ) : EReal) - 1 = ((y 1 - 1 : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.coe_one]
  rw [e10] at h10
  rw [e01] at h01
  have h0 : ((0 : ℝ) : EReal) ≤ conj Fz y := by simpa using h00
  have h11' : ((y 0 + y 1 : ℝ) : EReal) ≤ conj Fz y := by simpa using h11
  set M := max (max 0 (y 0 + y 1)) (max (y 0 - 1) (y 1 - 1)) with hM
  have hMc : ((M : ℝ) : EReal) ≤ conj Fz y := by
    rw [hM]
    have hmono : Monotone (fun r : ℝ => (r : EReal)) := EReal.coe_strictMono.monotone
    simp only [hmono.map_max]
    exact max_le (max_le h0 h11') (max_le h10 h01)
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) hMc
  have m1 : 0 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have m2 : y 0 + y 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have m3 : y 0 - 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have m4 : y 1 - 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨a0, a1⟩ := hp 0
  obtain ⟨b0, b1⟩ := hp 1
  rcases le_total (p 1) (p 0) with h | h
  · rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left m1 (by linarith : (0:ℝ) ≤ 1 - p 0),
      mul_le_mul_of_nonneg_left m2 b0, mul_le_mul_of_nonneg_left m3 (by linarith : (0:ℝ) ≤ p 0 - p 1)]
  · rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left m1 (by linarith : (0:ℝ) ≤ 1 - p 1),
      mul_le_mul_of_nonneg_left m2 a0, mul_le_mul_of_nonneg_left m4 (by linarith : (0:ℝ) ≤ p 1 - p 0)]

lemma conj_le (y : Fin 2 → ℝ) (h : y 0 + y 1 = 0) (h' : |y 0| ≤ 1) : conj Fz y ≤ 0 := by
  unfold conj
  refine iSup_le fun x => ?_
  simp only [Fz, Fin.sum_univ_two]
  split_ifs with hb hne
  · rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    obtain ⟨a0, a1⟩ := hb 0
    obtain ⟨b0, b1⟩ := hb 1
    have : y 1 = - y 0 := by linarith
    rw [this]
    have hx : |x 0 - x 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have := abs_mul (y 0) (x 0 - x 1)
    have := le_abs_self (y 0 * (x 0 - x 1))
    nlinarith [abs_nonneg (y 0), abs_nonneg (x 0 - x 1), mul_le_mul h' hx (abs_nonneg _) zero_le_one]
  · push Not at hne
    rw [hne, sub_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have : (y 0 + y 1) * x 1 = 0 := by rw [h]; ring
    linarith
  · simp

lemma biconj_eq (p : Fin 2 → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    biconj Fz p = ((|p 0 - p 1| : ℝ) : EReal) := by
  apply le_antisymm
  · unfold biconj
    refine iSup_le fun y => ?_
    refine le_trans (EReal.sub_le_sub le_rfl (conj_ge y p hp)) ?_
    rw [Fin.sum_univ_two, ← EReal.coe_sub]
    exact le_of_eq (by congr 1; ring)
  · unfold biconj
    rcases le_total (p 1) (p 0) with h | h
    · refine le_iSup_of_le ![1, -1] ?_
      refine le_trans ?_ (EReal.sub_le_sub le_rfl (conj_le ![1, -1] (by simp) (by simp)))
      rw [sub_zero, EReal.coe_le_coe_iff, abs_of_nonneg (by linarith)]
      simp [Fin.sum_univ_two]
    · refine le_iSup_of_le ![-1, 1] ?_
      refine le_trans ?_ (EReal.sub_le_sub le_rfl (conj_le ![-1, 1] (by simp) (by simp)))
      rw [sub_zero, EReal.coe_le_coe_iff, abs_of_nonpos (by linarith)]
      simp [Fin.sum_univ_two]

lemma lack_eq : lackOfConvexity Fz = 1 := by
  apply le_antisymm
  · unfold lackOfConvexity
    refine iSup₂_le fun x hx => ?_
    have hb : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
      by_contra hb
      exact hx (by simp [Fz, hb])
    rw [biconj_eq x hb]
    simp only [Fz, if_pos hb]
    have := abs_nonneg (x 0 - x 1)
    split_ifs
    · rw [← EReal.coe_one, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
    · rw [← EReal.coe_zero, ← EReal.coe_sub, ← EReal.coe_one, EReal.coe_le_coe_iff]; linarith
  · have key : ∀ r : ℝ, r < 1 → (r : EReal) < lackOfConvexity Fz := by
      intro r hr
      set δ := min ((1 - r) / 2) 1 with hδ
      have hδ0 : 0 < δ := lt_min (by linarith) one_pos
      have hδ1 : δ ≤ 1 := min_le_right _ _
      have hδ2 : δ ≤ (1 - r) / 2 := min_le_left _ _
      have hb : ∀ j, 0 ≤ (![δ, 0] : Fin 2 → ℝ) j ∧ (![δ, 0] : Fin 2 → ℝ) j ≤ 1 := by
        intro j; fin_cases j <;> simp <;> constructor <;> linarith
      have hF : Fz ![δ, 0] = 1 := by
        simp only [Fz, if_pos hb]
        simp [hδ0.ne']
      unfold lackOfConvexity
      refine lt_of_lt_of_le ?_ (le_iSup₂_of_le (![δ, 0] : Fin 2 → ℝ) (by rw [hF]; exact EReal.coe_ne_top 1) le_rfl)
      rw [hF, biconj_eq _ hb]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, abs_of_pos hδ0]
      rw [← EReal.coe_one, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      linarith
    refine le_of_forall_lt fun c hc => ?_
    induction c using EReal.rec with
    | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe 0) (key 0 one_pos).le
    | top => exact absurd hc (by simp)
    | coe r => exact key r (by exact_mod_cast hc)
end NaiveFSRhoAux

theorem solution :
    let F : (Fin 2 → ℝ) → EReal := fun p =>
      if ∀ j, 0 ≤ p j ∧ p j ≤ 1 then (if p 0 ≠ p 1 then 1 else 0) else ⊤
    (∀ p : Fin 2 → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ 1) →
        NaiveFS.Multinomial.biconj F p = ((|p 0 - p 1| : ℝ) : EReal)) ∧
      NaiveFS.Multinomial.lackOfConvexity F = 1 :=
  ⟨NaiveFSRhoAux.biconj_eq, NaiveFSRhoAux.lack_eq⟩
