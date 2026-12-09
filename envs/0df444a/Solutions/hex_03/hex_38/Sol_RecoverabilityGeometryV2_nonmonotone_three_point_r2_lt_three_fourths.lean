-- Prove2me | solution 1 for RecoverabilityGeometryV2.nonmonotone_three_point_r2_lt_three_fourths
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:48:05.474167+00:00
-- url     : https://prove2.me/submissions/17910704-5c15-438c-9b60-e2c8e2f5cedd

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ
import Theorems.hex_df.hex_51.Thm_RecoverabilityGeometryV2_nonmonotone_r2_gap_identity

open RecoverabilityGeometryV2

theorem solution (a b : Int) (ha : a > b) (hb : b > 0) :
    4 * (3 * ((a - b) * (a - b))) < 3 * (4 * (a * a - a * b + b * b)) := by
  have hgap := nonmonotone_r2_gap_identity a b
  have hab : a * b > 0 := Int.mul_pos (by omega) hb
  omega
