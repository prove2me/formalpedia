-- Prove2me | solution 1 for HeavyTailNV.Tail.theorem_4_3_a
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T06:07:06.277913+00:00
-- url     : https://prove2.me/submissions/a6a3c5dd-296a-458d-8af6-bc9ad6b87294

import Mathlib
import Definitions.hex_4e.hex_09.Def_HeavyTailNV_Tail_Model
import Theorems.hex_8d.hex_b6.Thm_HeavyTailNV_Tail_theorem_4_3
namespace HeavyTailNV.Tail

theorem _root_.solution (α m1 ma : ℝ) (hα : 1 < α) (hm1 : 0 < m1)
    (hma : m1 ^ α < ma) :
    IsRegularlyVarying (worstCase m1 ma α) (-(α - 1)) := by
  first
  | exact ((HeavyTailNV.Tail.theorem_4_3 α m1 ma hα hm1 hma)).1
  | (intros; exact ((HeavyTailNV.Tail.theorem_4_3 α m1 ma hα hm1 hma)).1)
  | (apply HeavyTailNV.Tail.theorem_4_3 <;> first | assumption | infer_instance)

end HeavyTailNV.Tail
