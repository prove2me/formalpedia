-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.zero_a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:51:10.710736+00:00
-- url     : https://prove2.me/submissions/54011e67-acc8-4928-8aa6-27e1f8921bcd

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution : (0 : PhiInt).a = 0 := rfl
end QseriesFormalization.Ch10.PhiInt
