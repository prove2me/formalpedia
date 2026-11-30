-- Prove2me | solution 1 for AaronsonAmbainis.Bridge.flipBit_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:26:03.155125+00:00
-- url     : https://prove2.me/submissions/7f611b18-ef8e-43da-9f77-ddb3f67570cd

import Definitions.hex_a5.hex_8b.Def_AaronsonAmbainis_Bridge_Capstone
import Definitions.hex_26.hex_88.Def_AaronsonAmbainis_Bridge_Instance
import Theorems.hex_a1.hex_32.Thm_AaronsonAmbainis_DetLow_flipSet_flipSet_singleton
import Theorems.hex_69.hex_1f.Thm_AaronsonAmbainis_DetLow_flipSet_singleton_self
import Theorems.hex_a4.hex_0b.Thm_AaronsonAmbainis_Row_sgn_false
import Theorems.hex_ba.hex_8d.Thm_AaronsonAmbainis_Row_sgn_true
attribute [local simp] AaronsonAmbainis.DetLow.flipSet_flipSet_singleton
attribute [local simp] AaronsonAmbainis.DetLow.flipSet_singleton_self
attribute [local simp] AaronsonAmbainis.Row.sgn_false
attribute [local simp] AaronsonAmbainis.Row.sgn_true



set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset MvPolynomial
namespace AaronsonAmbainis.Bridge
theorem _root_.solution {N : ℕ} (Y : Fin N → Bool) (i : Fin N) : flipBit Y i i = !Y i := by
  simp [flipBit]
end AaronsonAmbainis.Bridge
