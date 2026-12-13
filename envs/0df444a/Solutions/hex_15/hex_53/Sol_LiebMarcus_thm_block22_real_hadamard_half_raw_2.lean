-- Prove2me | solution 2 for LiebMarcus.thm_block22_real_hadamard_half_raw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:11.629577+00:00
-- url     : https://prove2.me/submissions/7ab3750f-3c6b-47e3-b27f-35ce872a51f8

import Mathlib
import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int
theorem solution :
    let d2 : S2Int := ⟨2, 0⟩
    let z0 : S2Int := ⟨0, 0⟩
    let sp : S2Int := ⟨0, 1⟩
    let sm : S2Int := ⟨0, -1⟩
    let H : List (List S2Int) :=
      [ [d2, z0, sp, sp],
        [z0, d2, sp, sm],
        [sp, sp, d2, z0],
        [sp, sm, z0, d2] ]
    let A : List (List S2Int) := [[d2, z0], [z0, d2]]
    let pH := permS2Int H
    let pA := permS2Int A
    pH.b = 0 ∧ pA.b = 0 ∧ pH.a = 48 ∧ pA.a * pA.a = 16 ∧ 2 * (pH.a - pA.a * pA.a) = 8 * 8 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
