-- Prove2me | solution 1 for QseriesFormalization.Ch10.negOnePowInt_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:28:28.754202+00:00
-- url     : https://prove2.me/submissions/ce29b39a-c4f5-4bbd-a82c-a81bfcfc8fe9

import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_even



set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (n : Int) : negOnePowInt (2 * n) = 1 := by
  apply negOnePowInt_even
  omega
end QseriesFormalization.Ch10
