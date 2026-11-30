-- Prove2me | solution 1 for AaronsonAmbainis.Bridge.explicitBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:59:43.736292+00:00
-- url     : https://prove2.me/submissions/2725c00e-b23c-4946-95b8-6522cd9249f3

import Definitions.hex_cf.hex_67.Def_AaronsonAmbainis_Chain
import Definitions.hex_00.hex_cb.Def_AaronsonAmbainis_Bridge_PrintedRow
import Definitions.hex_9b.hex_f3.Def_AaronsonAmbainis_Bridge_PrintedAA
import Definitions.hex_ac.hex_87.Def_AaronsonAmbainis_Conjecture
import Definitions.hex_a5.hex_8b.Def_AaronsonAmbainis_Bridge_Capstone
import Theorems.hex_98.hex_9b.Thm_AaronsonAmbainis_Bridge_rpow_five_halves
import Theorems.hex_3f.hex_c5.Thm_AaronsonAmbainis_Bridge_zo_sqrt_of_mainTheorem
import Theorems.hex_6d.hex_ce.Thm_AaronsonAmbainis_mainTheorem


set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset MvPolynomial
namespace AaronsonAmbainis.Bridge
theorem _root_.solution : ExplicitBound := by
  intro N d p hp hrange ε hε hvar
  rw [rpow_five_halves hε.le]
  exact zo_sqrt_of_mainTheorem AaronsonAmbainis.mainTheorem N d p hp hrange ε hε hvar
end AaronsonAmbainis.Bridge
