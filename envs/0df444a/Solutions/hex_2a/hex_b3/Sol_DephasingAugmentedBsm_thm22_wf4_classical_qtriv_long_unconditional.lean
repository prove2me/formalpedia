-- Prove2me | solution 1 for DephasingAugmentedBsm.thm22_wf4_classical_qtriv_long_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:09:44.971251+00:00
-- url     : https://prove2.me/submissions/e827b2df-308a-48df-ba38-6a7e4dbbd470

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_67.hex_1c.Thm_DephasingAugmentedBsm_int_mul_pos

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (alN beN D : Int)
    (hD : 0 < D) (hbe : 0 < beN) (hal : beN ≤ alN) :
    0 < wf4TrivClDetHom beN alN D ∧ 0 < wf4TrivClTrHom alN beN D := by
  have halpos : 0 < alN := by omega
  have ha2 : 0 < alN ^ 2 := by have := int_mul_pos halpos halpos; grind
  have hb2 : 0 < beN ^ 2 := by have := int_mul_pos hbe hbe; grind
  have ha3 : 0 < alN ^ 3 := by have := int_mul_pos ha2 halpos; grind
  have hD2 : 0 < D ^ 2 := by have := int_mul_pos hD hD; grind
  have hD3 : 0 < D ^ 3 := by have := int_mul_pos hD2 hD; grind
  have hD4 : 0 < D ^ 4 := by have := int_mul_pos hD3 hD; grind
  constructor
  · have hp1 : 0 < 12 * alN ^ 2 * beN ^ 2 * (3 * alN - beN) :=
      int_mul_pos (int_mul_pos (int_mul_pos (by omega) ha2) hb2) (by omega)
    have hp2 : 0 < 84 * alN ^ 2 * beN ^ 2 * D := int_mul_pos (int_mul_pos (int_mul_pos (by omega) ha2) hb2) hD
    have hp3 : 0 < 49 * alN * beN ^ 2 * D ^ 2 := int_mul_pos (int_mul_pos (int_mul_pos (by omega) halpos) hb2) hD2
    have hp4 : 0 < 36 * alN ^ 3 * beN * D := int_mul_pos (int_mul_pos (int_mul_pos (by omega) ha3) hbe) hD
    have hp5 : 0 < 93 * alN ^ 2 * beN * D ^ 2 := int_mul_pos (int_mul_pos (int_mul_pos (by omega) ha2) hbe) hD2
    have hp6 : 0 < 108 * alN * beN * D ^ 3 := int_mul_pos (int_mul_pos (int_mul_pos (by omega) halpos) hbe) hD3
    have hp7 : 0 < 63 * beN * D ^ 4 := int_mul_pos (int_mul_pos (by omega) hbe) hD4
    have hp8 : 0 < 36 * alN ^ 2 * D ^ 3 := int_mul_pos (int_mul_pos (by omega) ha2) hD3
    have hp9 : 0 < 21 * alN * D ^ 4 := int_mul_pos (int_mul_pos (by omega) halpos) hD4
    have hrew : wf4TrivClDetHom beN alN D =
        12 * alN ^ 2 * beN ^ 2 * (3 * alN - beN)
        + 84 * alN ^ 2 * beN ^ 2 * D + 49 * alN * beN ^ 2 * D ^ 2 + 36 * alN ^ 3 * beN * D
        + 93 * alN ^ 2 * beN * D ^ 2 + 108 * alN * beN * D ^ 3 + 63 * beN * D ^ 4
        + 36 * alN ^ 2 * D ^ 3 + 21 * alN * D ^ 4 := by
      unfold wf4TrivClDetHom; grind
    omega
  · have t1 : 0 < 12 * alN ^ 2 * beN ^ 2 := int_mul_pos (int_mul_pos (by omega) ha2) hb2
    have t2 : 0 < 28 * alN ^ 2 * beN * D := int_mul_pos (int_mul_pos (int_mul_pos (by omega) ha2) hbe) hD
    have t3 : 0 < 24 * alN * beN ^ 2 * D := int_mul_pos (int_mul_pos (int_mul_pos (by omega) halpos) hb2) hD
    have t4 : 0 < 31 * alN * beN * D ^ 2 := int_mul_pos (int_mul_pos (int_mul_pos (by omega) halpos) hbe) hD2
    have t5 : 0 < 36 * alN * D ^ 3 := int_mul_pos (int_mul_pos (by omega) halpos) hD3
    have t6 : 0 < 24 * beN * D ^ 3 := int_mul_pos (int_mul_pos (by omega) hbe) hD3
    have t7 : 0 < 7 * D ^ 4 := int_mul_pos (by omega) hD4
    unfold wf4TrivClTrHom; omega
