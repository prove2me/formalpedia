-- Prove2me | solution 1 for QseriesFormalization.Ch10.not_both_bad_iota
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:23:17.92898+00:00
-- url     : https://prove2.me/submissions/0b6d93a5-56f9-493f-bbc5-d16a6ea3b4da

import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
import Theorems.hex_6f.hex_80.Thm_QseriesFormalization_Ch10_iota_star_eq_zero_of_iota_eq_two

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    (x : PhiInt) (c : SectorCert x) (hx : toF4 x ≠ (0, 0)) :
    ¬ ConjugateBadPair x c := by
  intro hbad
  rcases hbad with ⟨hx_bad, hstar_bad⟩
  have hstar_zero := iota_star_eq_zero_of_iota_eq_two x c hx hx_bad
  rw [BadIota] at hstar_bad
  rw [hstar_bad] at hstar_zero
  exact (by decide : ¬ ((2 : ZMod 3) = 0)) hstar_zero
end QseriesFormalization.Ch10
