-- Prove2me | solution 1 for QseriesFormalization.Ch10.primeLevel_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:03:30.867134+00:00
-- url     : https://prove2.me/submissions/6c128f09-c76f-4662-b599-f5a9febdcf0c

import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Mathlib.Tactic
import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution {p : Nat} (hp10 : p % 10 = 1) :
    10 * ((p - 1) / 10) + 1 = p := by
  omega
end QseriesFormalization.Ch10
