-- Prove2me | solution 1 for DenseClusteringDyadicV3.dyadic_prefactor_elimination_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:50:38.863947+00:00
-- url     : https://prove2.me/submissions/9014f098-480d-4cac-bc37-30a78dde61e7

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE
import Theorems.hex_76.hex_c8.Thm_DenseClusteringDyadicV3_bernoulli_cleared_inequality
import Theorems.hex_fb.hex_2d.Thm_DenseClusteringDyadicV3_int_pow_pos

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution
    (a0 a1 r C : Int) (ha0 : 0 < a0) (hr : 0 < r) (hC : 0 ≤ C)
    (hgt : a0 * r < a1)
    (hbound : ∀ k : Nat, a1 ^ (2 ^ k) ≤ a0 ^ (2 ^ k - 1) * C * r ^ (2 ^ k)) :
    False := by
  let q := a0 * r
  let d := a1 - a0 * r
  have hq : 0 < q := Int.mul_pos ha0 hr
  have hd : 0 < d := by omega
  have h2pow_gt : ∀ n : Nat, n < 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ m ihm =>
      have : 2 ^ (m + 1) = 2 ^ m * 2 := rfl
      omega
  let k : Nat := (r * C).toNat + 1
  let N : Nat := 2 ^ k
  have hN_pos : 1 ≤ N := Nat.one_le_two_pow
  have hN_gt : (r * C) < (N : Int) := by
    have hk_lt : k < 2 ^ k := h2pow_gt k
    have hrc_nn : 0 ≤ r * C := Int.mul_nonneg (by omega) hC
    have hto : ((r * C).toNat : Int) = r * C := Int.toNat_of_nonneg hrc_nn
    omega
  have hB := bernoulli_cleared_inequality q d hq (by omega) N
  have hqd : q + d = a1 := by grind
  rw [hqd] at hB
  have hbd := hbound k
  have hmul_a0 : a0 * a1 ^ N ≤ a0 * (a0 ^ (N - 1) * C * r ^ N) :=
    Int.mul_le_mul_of_nonneg_left hbd (by omega)
  have ha0_pow : a0 * a0 ^ (N - 1) = a0 ^ N := by
    have hN1 : N - 1 + 1 = N := by omega
    rw [← hN1, Int.pow_succ]
    grind
  have hq_pow : a0 ^ N * r ^ N = q ^ N := by
    show a0 ^ N * r ^ N = (a0 * r) ^ N
    clear hB hbd hmul_a0 ha0_pow hN_pos hN_gt hqd
    induction N with
    | zero => rw [Int.pow_zero, Int.pow_zero, Int.pow_zero]; omega
    | succ m ihm =>
      rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ← ihm]
      grind
  have ha0_bd : a0 * a1 ^ N ≤ C * q ^ N := by
    have hrew : a0 * (a0 ^ (N - 1) * C * r ^ N) = C * (a0 * a0 ^ (N - 1) * r ^ N) := by grind
    rw [hrew, ha0_pow, hq_pow] at hmul_a0
    exact hmul_a0
  have hq_bd : q * a1 ^ N ≤ (r * C) * q ^ N := by
    have hmul_r := Int.mul_le_mul_of_nonneg_left ha0_bd (by omega : 0 ≤ r)
    have h1 : r * (a0 * a1 ^ N) = q * a1 ^ N := by grind
    have h2 : r * (C * q ^ N) = (r * C) * q ^ N := by grind
    rw [h1, h2] at hmul_r
    exact hmul_r
  have hqN_pos : 0 < q ^ N := int_pow_pos q hq N
  have hqN1_pos : 0 < q ^ (N + 1) := int_pow_pos q hq (N + 1)
  have hNd_ge : (N : Int) * d ≥ (N : Int) := by
    have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ d) (by omega : (0 : Int) ≤ (N : Int))
    omega
  have hgt_pow : (r * C) * q ^ N < (N : Int) * d * q ^ N :=
    Int.mul_lt_mul_of_pos_right (by omega) hqN_pos
  omega
