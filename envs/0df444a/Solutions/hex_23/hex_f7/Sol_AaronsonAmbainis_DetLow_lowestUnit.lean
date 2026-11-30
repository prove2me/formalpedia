-- Prove2me | solution 1 for AaronsonAmbainis.DetLow.lowestUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T22:58:29.931707+00:00
-- url     : https://prove2.me/submissions/a07b189c-1ac3-4874-9962-582ee77e828a

import Definitions.hex_cc.hex_1c.Def_AaronsonAmbainis_DetLow_Unit
import Definitions.hex_db.hex_5c.Def_AaronsonAmbainis_DetLow_NonZero
import Definitions.hex_21.hex_d1.Def_AaronsonAmbainis_DetLow_RowOps
import Definitions.hex_de.hex_0e.Def_AaronsonAmbainis_DetLow_Degree
import Definitions.hex_ec.hex_e4.Def_AaronsonAmbainis_DetLow_Count
import Definitions.hex_cb.hex_79.Def_AaronsonAmbainis_DetLow_Main
import Theorems.hex_8a.hex_e1.Thm_AaronsonAmbainis_DetLow_isLowest_of_unit_mul
import Theorems.hex_67.hex_68.Thm_AaronsonAmbainis_DetLow_isLowest_unit_mul


set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.DetLow
open Finset MvPolynomial
namespace AaronsonAmbainis.DetLow
theorem _root_.solution : AaronsonAmbainis.LowestUnit := by
  intro ι _ u q hu m
  exact ⟨isLowest_of_unit_mul u q hu m, isLowest_unit_mul u q hu m⟩
end AaronsonAmbainis.DetLow
