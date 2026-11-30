-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.intCast_a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:28:17.875074+00:00
-- url     : https://prove2.me/submissions/07f010c4-19a8-496f-ad1e-820e4a25ae1a

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
namespace PhiInt
theorem _root_.solution (n : Int) : ((n : PhiInt).a) = n := rfl
end PhiInt
end QseriesFormalization.Ch10
