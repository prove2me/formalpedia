-- Prove2me | solution 1 for DephasingAugmentedBsm.thm23_wf4_qtriv_theta_monotonicity_and_c24_recovery
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:10:02.006498+00:00
-- url     : https://prove2.me/submissions/df435427-990c-4010-9f94-1201eb9f702a

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_67.hex_1c.Thm_DephasingAugmentedBsm_int_mul_pos

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (al be : Int) (hal : 0 < al) (hbe : 0 < be) :
    0 < wf4TrivThCoeff al be ∧
    48 * (2 + 6 * al * be) * wf4TrivClDetNum al be - 47 * wf4TrivThCoeff al be =
      4 * (2592 * be ^ 4 * al ^ 3 + 2592 * be ^ 4 * al ^ 2 - 2556 * be ^ 3 * al ^ 4
           + 4356 * be ^ 3 * al ^ 3 + 7560 * be ^ 3 * al ^ 2 + 3456 * be ^ 3 * al
           - 3387 * be ^ 2 * al ^ 3 + 8100 * be ^ 2 * al ^ 2 + 3462 * be ^ 2 * al
           + 864 * be ^ 2 + 683 * be * al ^ 2 + 2592 * be * al + 222 * be + 666 * al) := by
  constructor
  · have ha2 : 0 < al ^ 2 := by have := int_mul_pos hal hal; grind
    have hb2 : 0 < be ^ 2 := by have := int_mul_pos hbe hbe; grind
    have ha3 : 0 < al ^ 3 := by have := int_mul_pos ha2 hal; grind
    have hb3 : 0 < be ^ 3 := by have := int_mul_pos hb2 hbe; grind
    have ha4 : 0 < al ^ 4 := by have := int_mul_pos ha3 hal; grind
    have t1 : 0 < 144 * al ^ 4 * be ^ 3 := int_mul_pos (int_mul_pos (by omega) ha4) hb3
    have t2 : 0 < 144 * al ^ 3 * be ^ 3 := int_mul_pos (int_mul_pos (by omega) ha3) hb3
    have t3 : 0 < 564 * al ^ 3 * be ^ 2 := int_mul_pos (int_mul_pos (by omega) ha3) hb2
    have t4 : 0 < 144 * al ^ 2 * be ^ 2 := int_mul_pos (int_mul_pos (by omega) ha2) hb2
    have t5 : 0 < 428 * al ^ 2 * be := int_mul_pos (int_mul_pos (by omega) ha2) hbe
    have t6 : 0 < 24 * al * be ^ 2 := int_mul_pos (int_mul_pos (by omega) hal) hb2
    unfold wf4TrivThCoeff; omega
  · unfold wf4TrivClDetNum wf4TrivThCoeff; grind
