-- Prove2me | solution 1 for ReinhartNDL.list_pairwise_sum_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:39:24.432658+00:00
-- url     : https://prove2.me/submissions/6ffff8c3-a4e5-46b6-a0eb-111099ffc3c8

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK
import Theorems.hex_4d.hex_07.Thm_ReinhartNDL_list_pairwise_product_sum_identity
import Theorems.hex_37.hex_f2.Thm_ReinhartNDL_sq_nonneg_int

open ReinhartNDL

theorem solution (ys : List Int) :
    -(listSqSum ys) ≤ 2 * pairwiseProdSum ys := by
  have hid := list_pairwise_product_sum_identity ys
  have hsq : 0 ≤ listSum ys * listSum ys := sq_nonneg_int (listSum ys)
  omega
