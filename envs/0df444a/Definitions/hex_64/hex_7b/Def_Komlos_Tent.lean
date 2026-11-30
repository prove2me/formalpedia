-- Prove2me | Definitions.hex_64.hex_7b.Def_Komlos_Tent
-- name    : Komlos_Tent
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T09:22:48.980198+00:00
-- url     : https://prove2.me/theorems/647b337f-1c3b-4549-abf7-f3b928aabc3d
-- title:
--   Tent
-- statement:
--   Definitions and structural lemmas for Tent, from gdahia and contributors (gdahia/komlos; see pinned Apache-2.0 LICENSE and source headers)'s pinned Komlós conjecture with constant 36 and Beck-Fiala bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Komlos
open Finset
noncomputable def tent (M : ℕ) (j : ℤ) : ℝ := max ((M : ℝ) - |(j : ℝ)|) 0
noncomputable def step (M : ℕ) (j : ℤ) : ℝ := tent M j - tent M (j - 1)
end Komlos


