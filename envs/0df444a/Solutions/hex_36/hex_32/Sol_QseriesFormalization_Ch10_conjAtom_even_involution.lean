-- Prove2me | solution 1 for QseriesFormalization.Ch10.conjAtom_even_involution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:25:09.74999+00:00
-- url     : https://prove2.me/submissions/d750f12a-4be4-43b7-a0e2-2065e3f38741

import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
import Theorems.hex_ff.hex_1c.Thm_QseriesFormalization_Ch10_conjAtom_even_formula

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (k t : Int) :
    conjAtom (conjAtom (k, 2 * t)) = (k, 2 * t) := by
  calc
    conjAtom (conjAtom (k, 2 * t)) = conjAtom (t, 2 * k) := by
      rw [conjAtom_even_formula]
    _ = (k, 2 * t) := conjAtom_even_formula t k
end QseriesFormalization.Ch10
