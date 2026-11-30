-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.mul_b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:57:38.699309+00:00
-- url     : https://prove2.me/submissions/a4589d38-3725-4ce6-ae75-167c3c8cc9e8

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution (x y : PhiInt) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
end QseriesFormalization.Ch10.PhiInt
