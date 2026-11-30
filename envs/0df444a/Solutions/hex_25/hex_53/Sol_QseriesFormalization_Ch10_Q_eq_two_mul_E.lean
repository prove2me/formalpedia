-- Prove2me | solution 1 for QseriesFormalization.Ch10.Q_eq_two_mul_E
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:14:57.22364+00:00
-- url     : https://prove2.me/submissions/3f8f0ad1-2d22-4b65-bf16-66b2170aa73b

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Theorems.hex_b4.hex_7c.Thm_QseriesFormalization_Ch10_two_mul_triZ

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (k r : Int) : Q k r = 2 * E k r := by
  unfold E Q
  linear_combination -two_mul_triZ r
end QseriesFormalization.Ch10
