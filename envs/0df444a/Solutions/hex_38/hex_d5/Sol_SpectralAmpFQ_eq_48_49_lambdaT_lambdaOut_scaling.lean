-- Prove2me | solution 1 for SpectralAmpFQ.eq_48_49_lambdaT_lambdaOut_scaling
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:29.157103+00:00
-- url     : https://prove2.me/submissions/9278c125-ead0-4418-9091-b88fbe009b95

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix ComplexOrder
open SpectralAmpFQ

noncomputable section

private lemma box_mono {r s : ℤ} (h : r ≤ s) : box r ⊆ box s := by
  exact Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc (neg_le_neg h) h

private lemma box_card (r : ℕ) : ((box r).card : ℝ) = (2 * (r : ℝ) + 1) ^ 3 := by
  have h : ((r : ℤ) + 1 + r).toNat = 2 * r + 1 := by omega
  simp [box, Int.card_Icc, h]

private lemma shell_norm (r : ℕ) (p : Mom) (hp : p ∉ box r) :
    ((r : ℝ) + 1) ^ 2 ≤ sqNorm p := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hp
  obtain ⟨i, hi⟩ := hp
  calc
    _ ≤ (p i : ℝ) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r + 1), le_abs]
      exact_mod_cast (show (r : ℤ) + 1 ≤ p i ∨ (r : ℤ) + 1 ≤ -p i by omega)
    _ ≤ sqNorm p :=
      Finset.single_le_sum (f := fun j => (p j : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

-- Each successive cubic shell contributes at most 26.
private lemma shell_sum (r : ℕ) :
    ∑ p ∈ box (↑(r + 1 : ℕ)) \ box r, 1 / sqNorm p ≤ 26 := by
  have hsub : box r ⊆ box (↑(r + 1 : ℕ)) := box_mono (by omega)
  have hc := congrArg (Nat.cast : ℕ → ℝ) (Finset.card_sdiff_add_card_eq_card hsub)
  rw [Nat.cast_add, box_card, box_card, show ((r + 1 : ℕ) : ℝ) = r + 1 by simp] at hc
  refine (Finset.sum_le_card_nsmul _ _ (1 / ((r : ℝ) + 1) ^ 2)
    (fun p hp => one_div_le_one_div_of_le (by positivity)
      (shell_norm r p (Finset.mem_sdiff.mp hp).2))).trans ?_
  rw [nsmul_eq_mul, mul_one_div, div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) r, sq_nonneg (r : ℝ)]

private lemma box_sum (r : ℕ) : ∑ p ∈ box r, 1 / sqNorm p ≤ 26 * (r : ℝ) := by
  induction r with
  | zero =>
    have hz : box 0 = {0} := by
      simp only [box, neg_zero, Finset.Icc_self]
      exact Fintype.piFinset_singleton (0 : Mom)
    simp [hz, sqNorm]
  | succ r ih =>
    have hsub : box r ⊆ box (↑(r + 1 : ℕ)) := box_mono (by omega)
    rw [← Finset.sum_sdiff hsub]
    refine (add_le_add (shell_sum r) ih).trans ?_
    rw [Nat.cast_succ]
    linarith

private lemma coeff_eq {Ω : ℝ} (hΩ : 0 < Ω) (p : Mom) :
    Cnu Ω p = 1 / (2 * Real.pi * cbrtVol Ω) * (1 / sqNorm p) := by
  have hv : 0 < cbrtVol Ω := Real.rpow_pos_of_pos hΩ _
  have hc : cbrtVol Ω ^ 3 = Ω := by
    unfold cbrtVol
    rw [← Real.rpow_mul_natCast hΩ.le]
    norm_num
  have hk : kSq Ω p = (2 * Real.pi / cbrtVol Ω) ^ 2 * sqNorm p := by
    unfold kSq sqNorm kvec
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hden : Ω * (2 * Real.pi / cbrtVol Ω) ^ 2 = (2 * Real.pi) ^ 2 * cbrtVol Ω := by
    nth_rw 1 [← hc]
    field_simp
  rw [Cnu, hk, ← mul_assoc, hden, div_mul_eq_div_div, mul_one_div]
  congr 1
  field_simp

theorem solution :
    (∃ c : ℝ, 0 < c ∧ ∀ (η n : ℕ), Odd n → ∀ Ω : ℝ, 0 < Ω →
      lamT η n Ω ≤ c * η * invSpacing n Ω ^ 2) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Odd n → ∀ Ω : ℝ, 0 < Ω →
      lamOut n Ω ≤ c * invSpacing n Ω) := by
  constructor
  · refine ⟨3 * Real.pi ^ 2 / 2, by positivity, ?_⟩
    intro η n hn Ω hΩ
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn.pos
    have hpow : Ω ^ ((2 : ℝ) / 3) = cbrtVol Ω ^ 2 := by
      unfold cbrtVol
      rw [← Real.rpow_mul_natCast hΩ.le]
      norm_num
    rw [lamT, hpow, invSpacing, div_pow, mul_assoc _ (η : ℝ), mul_div_assoc (η : ℝ)]
    have hs : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hn') (sub_le_self _ zero_le_one) _
    gcongr
  · refine ⟨26 / (2 * Real.pi), by positivity, ?_⟩
    intro n _ Ω hΩ
    have hv : 0 < cbrtVol Ω := Real.rpow_pos_of_pos hΩ _
    have hsub : gridG0 n ⊆ box n :=
      (Finset.erase_subset _ _).trans (box_mono (by omega))
    have hsum : ∑ p ∈ gridG0 n, 1 / sqNorm p ≤ 26 * (n : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans (box_sum n)
      intro p _ _
      unfold sqNorm
      positivity
    unfold lamOut invSpacing
    simp_rw [coeff_eq hΩ, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    ring
