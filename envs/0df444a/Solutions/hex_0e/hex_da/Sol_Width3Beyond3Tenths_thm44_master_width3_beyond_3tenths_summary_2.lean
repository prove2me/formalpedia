-- Prove2me | solution 2 for Width3Beyond3Tenths.thm44_master_width3_beyond_3tenths_summary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:32:10.610797+00:00
-- url     : https://prove2.me/submissions/1eaf9d97-e75c-4850-82c2-96ab9ceec4eb

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_14.hex_c2.Thm_Width3Beyond3Tenths_thm01_cert_gt_three_tenths
import Theorems.hex_96.hex_67.Thm_Width3Beyond3Tenths_thm05_p9_neg_at_d_cert
import Theorems.hex_94.hex_b9.Thm_Width3Beyond3Tenths_thm06_p9_pos_at_d_other
import Theorems.hex_cc.hex_0a.Thm_Width3Beyond3Tenths_thm21_universal_r_chain_r2_at_03045
import Theorems.hex_93.hex_aa.Thm_Width3Beyond3Tenths_thm26_s6_exact_quadratic_at_03045
import Theorems.hex_4e.hex_d4.Thm_Width3Beyond3Tenths_thm38_s5_exact_area_sum
import Theorems.hex_e7.hex_b2.Thm_Width3Beyond3Tenths_thm39_s5_exact_64x64_partition

open Width3Beyond3Tenths

theorem solution :
    (15221 : Int) * 10 > 3 * 50000 ∧
    p9Hom 15221 50000 < 0 ∧
    p9Hom 3045 10000 > 0 ∧
    sumArea64 (qtreeLeaves s5Tree) = 4096 ∧
    (∀ x y : Nat, x < 64 → y < 64 → countCovering x y (qtreeLeaves s5Tree) = 1) ∧
    5 * (3045 : Int) * 3045 + 5 * 3045 * 10000 < 2 * 10000 * 10000 ∧
    2 * (10000 : Int) * 10000 - 5 * 3045 * 10000 - 5 * 3045 * 3045 > 0 := by
  refine ⟨thm01_cert_gt_three_tenths, thm05_p9_neg_at_d_cert, thm06_p9_pos_at_d_other,
          thm38_s5_exact_area_sum, thm39_s5_exact_64x64_partition,
          thm21_universal_r_chain_r2_at_03045, thm26_s6_exact_quadratic_at_03045⟩
