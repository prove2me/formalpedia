-- Prove2me | solution 1 for DephasingAugmentedBsm.thm21_wf4_classical_qtriv_dominated_by_qvec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:09:27.845226+00:00
-- url     : https://prove2.me/submissions/9419e469-84ed-4493-8080-80525f4723b2

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_67.hex_1c.Thm_DephasingAugmentedBsm_int_mul_pos

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (alN beN d : Int)
    (hd : 0 < d) (hbe : 0 < beN) (hal_lo : beN ≤ alN) (hal_hi : alN ≤ 2 * beN + 6 * d) :
    0 < wf4TrivClDetHom alN beN (5 * d) := by
  have hal : 0 < alN := by omega
  have hD : 0 < 5 * d := by omega
  have ha2 : 0 < alN ^ 2 := by have := int_mul_pos hal hal; grind
  have hb2 : 0 < beN ^ 2 := by have := int_mul_pos hbe hbe; grind
  have hD2 : 0 < (5 * d) ^ 2 := by have := int_mul_pos hD hD; grind
  have hD3 : 0 < (5 * d) ^ 3 := by have := int_mul_pos hD2 hD; grind
  have hD4 : 0 < (5 * d) ^ 4 := by have := int_mul_pos hD3 hD; grind
  have hlin : 0 < 3 * beN + 7 * (5 * d) - alN := by omega
  have hp1 : 0 < 12 * alN ^ 2 * beN ^ 2 * (3 * beN + 7 * (5 * d) - alN) :=
    int_mul_pos (int_mul_pos (int_mul_pos (by omega) ha2) hb2) hlin
  have hp2 : 0 < 49 * alN ^ 2 * beN * (5 * d) ^ 2 :=
    int_mul_pos (int_mul_pos (int_mul_pos (by omega) ha2) hbe) hD2
  have hp3 : 0 < 36 * alN * beN ^ 3 * (5 * d) := by
    have hb3 : 0 < beN ^ 3 := by have := int_mul_pos hb2 hbe; grind
    exact int_mul_pos (int_mul_pos (int_mul_pos (by omega) hal) hb3) hD
  have hp4 : 0 < 93 * alN * beN ^ 2 * (5 * d) ^ 2 :=
    int_mul_pos (int_mul_pos (int_mul_pos (by omega) hal) hb2) hD2
  have hp5 : 0 < 108 * alN * beN * (5 * d) ^ 3 :=
    int_mul_pos (int_mul_pos (int_mul_pos (by omega) hal) hbe) hD3
  have hp6 : 0 < 63 * alN * (5 * d) ^ 4 :=
    int_mul_pos (int_mul_pos (by omega) hal) hD4
  have hp7 : 0 < 36 * beN ^ 2 * (5 * d) ^ 3 :=
    int_mul_pos (int_mul_pos (by omega) hb2) hD3
  have hp8 : 0 < 21 * beN * (5 * d) ^ 4 :=
    int_mul_pos (int_mul_pos (by omega) hbe) hD4
  have hrew : wf4TrivClDetHom alN beN (5 * d) =
      12 * alN ^ 2 * beN ^ 2 * (3 * beN + 7 * (5 * d) - alN)
      + 49 * alN ^ 2 * beN * (5 * d) ^ 2
      + 36 * alN * beN ^ 3 * (5 * d)
      + 93 * alN * beN ^ 2 * (5 * d) ^ 2
      + 108 * alN * beN * (5 * d) ^ 3
      + 63 * alN * (5 * d) ^ 4
      + 36 * beN ^ 2 * (5 * d) ^ 3
      + 21 * beN * (5 * d) ^ 4 := by
    unfold wf4TrivClDetHom; grind
  omega
