-- Prove2me | Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy
-- name    : Komlos_Discrepancy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T09:22:54.281132+00:00
-- url     : https://prove2.me/theorems/fe4ca962-df94-44a6-9ec7-a317b328d430
-- title:
--   Discrepancy
-- statement:
--   Definitions and structural lemmas for Discrepancy, from gdahia and contributors (gdahia/komlos; see pinned Apache-2.0 LICENSE and source headers)'s pinned Komlós conjecture with constant 36 and Beck-Fiala bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Komlos
open Finset Matrix
variable {m n : Type*}
def IsColouring (χ : n → ℝ) : Prop := ∀ j, χ j = 1 ∨ χ j = -1
def ofBool (b : n → Bool) : n → ℝ := fun j ↦ if b j then 1 else -1
noncomputable def colouringDiscrepancy [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (χ : n → ℝ) : ℝ := ‖A *ᵥ χ‖
noncomputable def discrepancy [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ⨅ b : n → Bool, colouringDiscrepancy A (ofBool b)
variable [Fintype m] [Fintype n]
end Komlos


