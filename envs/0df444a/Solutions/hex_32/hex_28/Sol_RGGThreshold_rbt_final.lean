-- Prove2me | solution 1 for RGGThreshold.rbt_final
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:25:27.055109+00:00
-- url     : https://prove2.me/submissions/41ff08bc-026c-4192-997f-b14c5f13e0c7

import Theorems.hex_25.hex_2d.Thm_RGGThreshold_rbt_f0
import Theorems.hex_64.hex_58.Thm_RGGThreshold_rbt_f1
import Theorems.hex_99.hex_d9.Thm_RGGThreshold_rbt_f2
import Theorems.hex_10.hex_c1.Thm_RGGThreshold_rbt_f3

open MeasureTheory

namespace RBTFin

open RGGThreshold

lemma lsum_split {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n) :
    lsumStep p d H v = rbtT1 p H v / Real.sqrt d + (rbtT2 p H v / d + rbtT3 p H v / d) := by
  unfold lsumStep rbtT1 rbtT2 rbtT3
  rw [← add_div]
  congr 1
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma log_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end RBTFin

open RGGThreshold RBTFin in
theorem solution : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ, ∀ c₀ : ℝ, 0 < c₀ →
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    ∀ v : Fin n, v.val + 1 < n → ∀ W : Fin n → Fin n → ℝ, projWn d v.val W →
    ∀ m e f : Fin n → ℝ, (∀ i, ¬ v < i → m i = 0 ∧ e i = 0 ∧ f i = 0) →
    (∀ i, v < i → |m i - (lam p H v i / Real.sqrt d +
        lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v)| ≤
      C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d)) →
    (∀ i, v < i → |e i - (1 + zp p * lam p H v i) / d| ≤
      C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n / (d * Real.sqrt d)) →
    (∀ i, v < i → 0 ≤ f i ∧ f i ≤ C₁ * Real.log n ^ B₁ / (d : ℝ) ^ 2) →
    (∀ i j, 0 ≤ rbtKap p d H v W i j) ∧
    ∃ R Aa : ℝ, (∀ i, ∑ j, |rbtM p d H v W i j| ≤ R) ∧
      (∀ i, |∑ j, rbtM p d H v W i j * m j| ≤ Aa) ∧
      rbtB d ^ 2 * R + rbtB d * Aa ≤ c₀ ∧
      4 * qfHalfVar (rbtM p d H v W) m e +
          C₁ * (rbtB d ^ 2 * R + rbtB d * Aa) * qfDelta2 (rbtM p d H v W) m (rbtB d) ≤ Real.log 4 ∧
      qfMean (rbtM p d H v W) m + qfHalfVar (rbtM p d H v W) m e - qfMeanY (rbtKap p d H v W) e +
          C₁ * ((rbtB d ^ 2 * R + rbtB d * Aa) * qfDelta2 (rbtM p d H v W) m (rbtB d) +
            Real.sqrt (qfVarY (rbtKap p d H v W) e f) +
            (rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j) ^ 2) ≤
        Avert p H v W + lsumStep p d H v + C * Real.log n ^ B * Rerr n d p := by
  intro K hK C₁ hC₁ B₁ c₀ hc₀
  obtain ⟨C0, B0, N0, hC0, h0⟩ := rbt_f0 K hK C₁ hC₁ B₁
  obtain ⟨Ca, Ba, Na, hCa, h1⟩ := rbt_f1 K hK C₁ hC₁ B₁
  obtain ⟨Cb, Bb, Nb, hCb, h2⟩ := rbt_f2 K hK C₁ hC₁ B₁
  obtain ⟨C3, B3, N3, hC3, h3⟩ := rbt_f3 K hK C₁ hC₁ B₁ c₀ hc₀ C0 B0
  refine ⟨C0 + Ca + Cb + C3, max (max B0 Ba) (max Bb B3), max (max (max N0 Na) (max Nb N3)) 3,
    by positivity, ?_⟩
  intro n hn p hp1 hp2 d hd1 hd2 hd3 H hH v hv W hW m e f hz hm he hf
  set C := C0 + Ca + Cb + C3 with hCdef
  set B := max (max B0 Ba) (max Bb B3) with hBdef
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hL1 : 1 ≤ Real.log n := log_ge_one hn3
  have hLp : ∀ B' : ℕ, B' ≤ B → Real.log n ^ B' ≤ Real.log n ^ B :=
    fun B' hB' => pow_le_pow_right₀ hL1 hB'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr : (0 : ℝ) < (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have hp0 : 0 < p := lt_of_lt_of_le (mul_pos hnr (pow_pos (by linarith) _)) hp1
  have hC0le : C0 ≤ C := by simp only [hCdef]; linarith
  have hCale : Ca ≤ C := by simp only [hCdef]; linarith
  have hCble : Cb ≤ C := by simp only [hCdef]; linarith
  have hC3le : C3 ≤ C := by simp only [hCdef]; linarith
  have hrange : ∀ (C' : ℝ) (B' : ℕ), 0 < C' → C' ≤ C → B' ≤ B → RbtRange C' B' n p d := by
    intro C' B' hC'0 hC' hB'
    refine ⟨le_trans (mul_le_mul_of_nonneg_left (hLp B' hB') hnr.le) hp1, hp2, le_trans ?_ hd1,
      hd2, hd3⟩
    have h1 : 0 ≤ (n : ℝ) ^ 2 * p := by positivity
    calc C' * (n : ℝ) ^ 2 * p * Real.log n ^ B' = C' * ((n : ℝ) ^ 2 * p) * Real.log n ^ B' := by
          ring
      _ ≤ C * ((n : ℝ) ^ 2 * p) * Real.log n ^ B := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hC' h1) (hLp B' hB')
            (by positivity) (by positivity)
      _ = _ := by ring
  have hhyp : RbtHyp K C₁ B₁ p d H v W m e f := ⟨hH, hv, hW, hz, hm, he, hf⟩
  have hN : ∀ N', N' ≤ max (max (max N0 Na) (max Nb N3)) 3 → N' ≤ n := fun N' h => le_trans h hn
  obtain ⟨hκ, hrow, hAa⟩ := h0 n (hN N0 (by simp)) p d
    (hrange C0 B0 hC0 hC0le (by simp [hBdef])) H v W m e f hhyp
  have hmean := h1 n (hN Na (by simp)) p d (hrange Ca Ba hCa hCale (by simp [hBdef]))
    H v W m e f hhyp
  have hvar := h2 n (hN Nb (by simp)) p d (hrange Cb Bb hCb hCble (by simp [hBdef]))
    H v W m e f hhyp
  have hd1' : (1 : ℝ) ≤ d := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ (12 / 5 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    linarith
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd1'
  have hR0 : 0 ≤ rbtR0 n p d := by unfold rbtR0; positivity
  have hA0 : 0 ≤ rbtA0 n p d := by unfold rbtA0; positivity
  have hRnn : 0 ≤ C0 * Real.log n ^ B0 * rbtR0 n p d := by positivity
  have hAnn : 0 ≤ C0 * Real.log n ^ B0 * Real.log d ^ B0 * rbtA0 n p d := by positivity
  obtain ⟨hδ, hlog4, herr⟩ := h3 n (hN N3 (by simp)) p d (hrange C3 B3 hC3 hC3le (by simp [hBdef]))
    H v W m e f hhyp (C0 * Real.log n ^ B0 * rbtR0 n p d)
    (C0 * Real.log n ^ B0 * Real.log d ^ B0 * rbtA0 n p d) hRnn hAnn le_rfl le_rfl
  refine ⟨hκ, _, _, hrow, hAa, hδ, hlog4, ?_⟩
  rw [lsum_split]
  have hRe : 0 ≤ Rerr n d p := by
    unfold Rerr
    have a1 : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hn0.le _
    have a2 : 0 ≤ p ^ (1 / 2 : ℝ) := Real.rpow_nonneg hp0.le _
    have a3 : 0 ≤ (n : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_nonneg hn0.le _
    have a4 : 0 ≤ (d : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have b1 : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) * p ^ (1 / 2 : ℝ) / d :=
      div_nonneg (mul_nonneg a1 a2) (Nat.cast_nonneg _)
    have b2 : 0 ≤ ((n : ℝ) ^ 3 * p ^ 2 + (n : ℝ) ^ (5 / 2 : ℝ)) / (d : ℝ) ^ (3 / 2 : ℝ) :=
      div_nonneg (by positivity) a4
    have b3 : 0 ≤ (n : ℝ) ^ 4 * p ^ 2 / (d : ℝ) ^ 2 := by positivity
    linarith
  have hLB : 0 ≤ Real.log n ^ B := by positivity
  have ea : Ca * Real.log n ^ Ba * Rerr n d p ≤ Ca * Real.log n ^ B * Rerr n d p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLp Ba (by simp [hBdef])) hCa.le) hRe
  have eb : Cb * Real.log n ^ Bb * Rerr n d p ≤ Cb * Real.log n ^ B * Rerr n d p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLp Bb (by simp [hBdef])) hCb.le) hRe
  have e3 : C3 * Real.log n ^ B3 * Rerr n d p ≤ C3 * Real.log n ^ B * Rerr n d p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLp B3 (by simp [hBdef])) hC3.le) hRe
  have e0 : 0 ≤ C0 * Real.log n ^ B * Rerr n d p := by positivity
  have eC : C * Real.log n ^ B * Rerr n d p = C0 * Real.log n ^ B * Rerr n d p +
      Ca * Real.log n ^ B * Rerr n d p + Cb * Real.log n ^ B * Rerr n d p +
      C3 * Real.log n ^ B * Rerr n d p := by simp only [hCdef]; ring
  linarith only [hmean, hvar, herr, ea, eb, e3, e0, eC]
