-- Prove2me | solution 1 for Komlos.gridEmb_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:58:54.961406+00:00
-- url     : https://prove2.me/submissions/c76f593a-a8c3-41c7-bb9a-81a85642b89e

module
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Definitions.hex_3c.hex_27.Def_Komlos_NearInvariant
public import Theorems.hex_57.hex_b0.Thm_Komlos_gridEmb_apply
public import Theorems.hex_66.hex_62.Thm_Komlos_cubeP_apply
public import Theorems.hex_e5.hex_17.Thm_Komlos_push_apply
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.cubeP_apply
attribute [local simp] Komlos.push_apply
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero
attribute [local simp] Komlos.tr_zero


attribute [local simp] Komlos.gridEmb_apply

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp
namespace Komlos
theorem _root_.solution {d N : ℕ} (hN : 0 < N) : Function.Injective (gridEmb d N) := by
  intro g g' h
  ext k
  exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 hN.ne')).1 (congrFun h k)
end Komlos
