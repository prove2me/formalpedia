-- Prove2me | solution 1 for LiebMarcus.triple_re_bound_12
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:43:02.321259+00:00
-- url     : https://prove2.me/submissions/36fbd659-49b1-4ab4-b8c2-8aae2b181d65

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_2c.hex_b3.Thm_LiebMarcus_gint_normSq_mul
import Theorems.hex_97.hex_f8.Thm_LiebMarcus_gint_re_sq_le_normSq
import Theorems.hex_fc.hex_00.Thm_LiebMarcus_int_sq_nonneg

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (b1 b2 c : GInt) :
    let z := GInt.mul (GInt.mul (GInt.conj b1) b2) c
    let R := 2 * z.re
    let s := b1.normSq + b2.normSq
    R * R ≤ s * s * c.normSq := by
  intro z R s
  have h1 : z.re * z.re ≤ z.normSq := gint_re_sq_le_normSq z
  have h2 : z.normSq = b1.normSq * b2.normSq * c.normSq := by
    dsimp only [z]
    rw [gint_normSq_mul, gint_normSq_mul]
    have hc : (GInt.conj b1).normSq = b1.normSq := by
      simp [GInt.conj, GInt.normSq, Int.neg_mul_neg]
    rw [hc]
  have h3 : 4 * (b1.normSq * b2.normSq) ≤ s * s := by
    have hsq := int_sq_nonneg (b1.normSq - b2.normSq)
    have hid : s * s - 4 * (b1.normSq * b2.normSq) =
        (b1.normSq - b2.normSq) * (b1.normSq - b2.normSq) := by
      dsimp only [s]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
          Int.mul_comm b2.normSq b1.normSq]
      omega
    omega
  have hc0 : 0 ≤ c.normSq := by
    simp only [GInt.normSq]
    have := int_sq_nonneg c.re; have := int_sq_nonneg c.im; omega
  have h4 : 4 * (b1.normSq * b2.normSq) * c.normSq ≤ s * s * c.normSq :=
    Int.mul_le_mul_of_nonneg_right h3 hc0
  have hR : R * R = 4 * (z.re * z.re) := by
    dsimp only [R]
    rw [Int.mul_assoc 2 z.re (2 * z.re), Int.mul_left_comm z.re 2 z.re, ← Int.mul_assoc 2 2]
    rfl
  rw [hR]
  have h5 : 4 * (z.re * z.re) ≤ 4 * z.normSq := by omega
  rw [h2] at h5
  have h6 : 4 * (b1.normSq * b2.normSq * c.normSq) =
      4 * (b1.normSq * b2.normSq) * c.normSq := by
    rw [← Int.mul_assoc]
  omega
