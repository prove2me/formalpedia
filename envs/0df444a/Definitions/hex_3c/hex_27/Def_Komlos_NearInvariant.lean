-- Prove2me | Definitions.hex_3c.hex_27.Def_Komlos_NearInvariant
-- name    : Komlos_NearInvariant
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:25:31.463801+00:00
-- url     : https://prove2.me/theorems/3c274cea-1258-489b-9ac6-aa28c6cad421
-- title:
--   Near Invariant
-- statement:
--   Definitions and structural lemmas for Near Invariant, from gdahia and contributors (gdahia/komlos; see pinned Apache-2.0 LICENSE and source headers)'s pinned Komlós conjecture with constant 36 and Beck-Fiala bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/NearInvariant.lean

module
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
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


set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Komlos
open Finset Finsupp
noncomputable def gridEmb (d N : ℕ) : (Fin d → ℤ) →+ (Fin d → ℝ) where
  toFun g k := (g k : ℝ) / N
  map_zero' := by
    ext k
    simp
  map_add' g g' := by
    ext k
    simp [add_div]
end Komlos


