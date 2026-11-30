-- Prove2me | solution 1 for QseriesFormalization.Ch10.prime_intro_mod3_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:50:41.815602+00:00
-- url     : https://prove2.me/submissions/6277ca26-5599-4f86-8d37-d358d11b16bd

import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
import Theorems.hex_41.hex_65.Thm_QseriesFormalization_Ch10_not_both_bad_iota

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    (x : PhiInt) (c : SectorCert x) (hx : toF4 x ≠ (0, 0)) :
    ¬ (BadIota x c ∧ BadIota (PhiInt.star x) (reflectedSectorCert x c)) :=
  not_both_bad_iota x c hx
end QseriesFormalization.Ch10
