-- Prove2me | solution 1 for Helfgott.a1_tail_29_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T22:50:59.684467+00:00
-- url     : https://prove2.me/submissions/5c9fced9-fc7b-4d1f-bc8d-524521b03419

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
set_option maxHeartbeats 4000000
open Real
open TernaryGoldbach.MinorArcs

lemma sqrt_le_of_sq_tail {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b ^ 2) : √a ≤ b :=
  (Real.sqrt_le_iff).2 ⟨hb, h⟩

lemma log_bound_tail {L : ℝ} (hL : 0 < L) :
    Real.log L ≤ 0.354 * √L + 1.46574 := by
  have hx : 0 < √L := Real.sqrt_pos.2 hL
  have hs : 0 < √(32 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hs)
  rw [Real.log_div hx.ne' hs.ne', Real.log_sqrt hL.le,
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 32)] at hlog
  have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
  have hs5 : (5.65 : ℝ) ≤ √32 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h2s : 2 / √(32 : ℝ) ≤ 0.354 := by
    rw [div_le_iff₀ hs]
    nlinarith
  have hlog32 : Real.log (32 : ℝ) ≤ 3.465735904 := by
    rw [h32]
    linarith [Real.log_two_lt_d9]
  have hxbound : 2 * (√L / √32) ≤ 0.354 * √L := by
    calc
      2 * (√L / √32) = (2 / √32) * √L := by ring
      _ ≤ 0.354 * √L := mul_le_mul_of_nonneg_right h2s (Real.sqrt_nonneg L)
  nlinarith

lemma main_bound_tail {L : ℝ} (hL : 29 ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) ≤
      5.96 * (2 * 0.15107 * L - 1.1720563) *
        (0.354 * √L + 1.46574 + 0.40105) := by
  have hL0 : 0 < L := by linarith
  have ht0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hFlog : Real.log (L - 1.7917) ≤ Real.log L :=
    Real.log_le_log (by linarith) (by linarith)
  have hGlog : Real.log (L - 6.0119) ≤ Real.log L :=
    Real.log_le_log (by linarith) (by linarith)
  have hF : a1F0 L ≤ 1.7882 * (Real.log L + 0.5341) := by
    unfold a1F0
    nlinarith
  have hX : a1X0 L ≤ L * (Real.log L + 0.268) := by
    have hmul := mul_le_mul_of_nonneg_left
      (sub_le_sub_right hGlog 0.732) (show 0 ≤ L - 1.0986 by linarith)
    unfold a1X0 a1G
    nlinarith
  have hB : a1B0 L = 0.15107 * L - 1.1720563 := by
    unfold a1B0
    ring
  have hFnonneg : 0 ≤ a1F0 L := by
    have := Real.log_nonneg (show 1 ≤ L - 1.7917 by linarith)
    unfold a1F0
    nlinarith
  have hGnonneg : 0 ≤ Real.log (L - 6.0119) :=
    Real.log_nonneg (by linarith)
  have hXnonneg : 0 ≤ a1X0 L := by
    have hmul := mul_le_mul_of_nonneg_left
      (show -0.732 ≤ a1G L by unfold a1G; linarith)
      (show 0 ≤ L - 1.0986 by linarith)
    unfold a1X0
    nlinarith
  have hBnonneg : 0 ≤ a1B0 L := by rw [hB]; nlinarith
  have hlogAM : (Real.log L + 0.5341) * (Real.log L + 0.268) ≤
      (Real.log L + 0.40105) ^ 2 := by
    nlinarith [sq_nonneg (0.5341 - 0.268 : ℝ)]
  have hLB : 4 * 0.15107 * L * a1B0 L ≤
      (2 * 0.15107 * L - 1.1720563) ^ 2 := by
    rw [hB]
    nlinarith [sq_nonneg (0.15107 * L - 1.1720563)]
  have hC : 3 * 1.7882 / 0.15107 ≤ (5.96 : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.15107)]
    norm_num
  have hprod : 12 * a1F0 L * a1X0 L * a1B0 L ≤
      (5.96 * (2 * 0.15107 * L - 1.1720563) *
        (Real.log L + 0.40105)) ^ 2 := by
    calc
      12 * a1F0 L * a1X0 L * a1B0 L ≤
          12 * (1.7882 * (Real.log L + 0.5341)) *
            (L * (Real.log L + 0.268)) * a1B0 L := by gcongr
      _ ≤ 12 * 1.7882 * (L * a1B0 L) * (Real.log L + 0.40105) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hlogAM
          (show 0 ≤ 12 * 1.7882 * L * a1B0 L by positivity)
        nlinarith
      _ = (3 * 1.7882 / 0.15107) * (4 * 0.15107 * L * a1B0 L) *
          (Real.log L + 0.40105) ^ 2 := by
        field_simp
        ring
      _ ≤ (3 * 1.7882 / 0.15107) *
          (2 * 0.15107 * L - 1.1720563) ^ 2 *
          (Real.log L + 0.40105) ^ 2 := by
        have hfactor : 0 ≤ (3 * 1.7882 / 0.15107) *
            (Real.log L + 0.40105) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hLB hfactor
        nlinarith
      _ ≤ (5.96 : ℝ) ^ 2 * (2 * 0.15107 * L - 1.1720563) ^ 2 *
          (Real.log L + 0.40105) ^ 2 := by
        have hs : 0 ≤ (2 * 0.15107 * L - 1.1720563) ^ 2 *
            (Real.log L + 0.40105) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hC hs
        nlinarith
      _ = (5.96 * (2 * 0.15107 * L - 1.1720563) *
          (Real.log L + 0.40105)) ^ 2 := by ring
  have hmain := sqrt_le_of_sq_tail
    (show 0 ≤ 5.96 * (2 * 0.15107 * L - 1.1720563) *
      (Real.log L + 0.40105) by nlinarith) hprod
  have ht := log_bound_tail hL0
  have hQ : 0 ≤ 5.96 * (2 * 0.15107 * L - 1.1720563) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left ht hQ
  nlinarith

lemma sec_bound_tail {L : ℝ} (hL : 29 ≤ L) :
    a1SEC L ≤
      4 * (0.49075 * (2.44949 / 4 * (1.01489 * 2.0795 * (1.02 * √L)) +
        0.007143 * ((1.41422 * √L) * L) +
        1.73207 * (√L + 0.19) + 0.028572 * (1.41422 * √L))) +
      8 * 1.4262 * 1.73207 * 0.347014 +
      4 * (0.05 * √L + 0.8) * (0.057144 + 0.13418 * (1.41422 * √L)) := by
  have hx : 0 ≤ √L := Real.sqrt_nonneg L
  have hx2 : √L * √L = L := Real.mul_self_sqrt (by linarith)
  have hxlow : (5.38 : ℝ) ≤ √L := by
    rw [Real.le_sqrt (by norm_num) (by linarith : (0 : ℝ) ≤ L)]
    nlinarith
  have hs6 : √(6 : ℝ) ≤ 2.44949 := sqrt_le_of_sq_tail (by norm_num) (by norm_num)
  have hs103 : √(1.03 : ℝ) ≤ 1.01489 :=
    sqrt_le_of_sq_tail (by norm_num) (by norm_num)
  have hsLadd : √(L + 0.9809) ≤ 1.02 * √L := by
    apply sqrt_le_of_sq_tail (by positivity)
    nlinarith
  have hs2L : √(2 * L - 7.1106) ≤ 1.41422 * √L := by
    apply sqrt_le_of_sq_tail (by positivity)
    nlinarith
  have hsLsub : √(L - 1.0986) ≤ √L := Real.sqrt_le_sqrt (by linarith)
  have hinv : 1 / √(L - 1.0986) ≤ 0.19 := by
    have hp : 0 < √(L - 1.0986) := Real.sqrt_pos.2 (by linarith)
    rw [div_le_iff₀ hp]
    have hl : (5.28 : ℝ) ≤ √(L - 1.0986) := by
      rw [Real.le_sqrt (by norm_num) (by linarith : (0 : ℝ) ≤ L - 1.0986)]
      nlinarith
    nlinarith
  have hsK : √(0.24083 * 0.50001 : ℝ) ≤ 0.347014 :=
    sqrt_le_of_sq_tail (by norm_num) (by norm_num)
  have hs2 : √(2 * L) ≤ 1.41422 * √L := by
    apply sqrt_le_of_sq_tail (by positivity)
    nlinarith
  have ht := log_bound_tail (show 0 < L by linarith)
  have hlog2 : Real.log (2 * L) ≤ Real.log L + 0.6931471808 := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : L ≠ 0)]
    linarith [Real.log_two_lt_d9]
  have hsF : √(0.24083 * a1F2 L / 2) ≤ 0.05 * √L + 0.8 := by
    apply sqrt_le_of_sq_tail (by positivity)
    unfold a1F2
    nlinarith [sq_nonneg √L]
  unfold a1SEC
  gcongr <;> nlinarith

lemma final_poly_tail {x : ℝ} (hx : 5.38 ≤ x) :
    5.96 * (2 * 0.15107 * x ^ 2 - 1.1720563) *
        (0.354 * x + 1.46574 + 0.40105) +
      4 * (0.49075 * (2.44949 / 4 * (1.01489 * 2.0795 * (1.02 * x)) +
        0.007143 * ((1.41422 * x) * x ^ 2) +
        1.73207 * (x + 0.19) + 0.028572 * (1.41422 * x))) +
      8 * 1.4262 * 1.73207 * 0.347014 +
      4 * (0.05 * x + 0.8) * (0.057144 + 0.13418 * (1.41422 * x)) ≤
    1.413 * x ^ 3 := by
  have hxx := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 5.38 by linarith)
  have hQ : 0 ≤ 0.75570316109802 * (x ^ 2 + 5.38 * x + 5.38 ^ 2) -
      3.399582314296 * (x + 5.38) -
      16851531723504490987 / 4000000000000000000 := by
    nlinarith
  have hprod := mul_nonneg (sub_nonneg.mpr hx) hQ
  nlinarith

lemma a1_tail_29 {L : ℝ} (hL : 29 ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hm := main_bound_tail hL
  have hs := sec_bound_tail hL
  have hx2 : √L * √L = L := Real.mul_self_sqrt (by linarith)
  have hxlow : (5.38 : ℝ) ≤ √L := by
    rw [Real.le_sqrt (by norm_num) (by linarith : (0 : ℝ) ≤ L)]
    nlinarith
  have hp := final_poly_tail hxlow
  calc
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤
        5.96 * (2 * 0.15107 * L - 1.1720563) *
          (0.354 * √L + 1.46574 + 0.40105) +
        (4 * (0.49075 * (2.44949 / 4 * (1.01489 * 2.0795 * (1.02 * √L)) +
          0.007143 * ((1.41422 * √L) * L) +
          1.73207 * (√L + 0.19) + 0.028572 * (1.41422 * √L))) +
        8 * 1.4262 * 1.73207 * 0.347014 +
        4 * (0.05 * √L + 0.8) * (0.057144 + 0.13418 * (1.41422 * √L))) :=
      add_le_add hm hs
    _ ≤ 1.413 * (L * √L) := by nlinarith

theorem solution {L : ℝ} (hL : (29 : ℝ) ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  exact a1_tail_29 hL

#print axioms solution
