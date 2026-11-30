-- Prove2me | Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
-- name    : Komlos_Distribution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T09:22:50.304937+00:00
-- url     : https://prove2.me/theorems/a64b3ba5-f3c4-4ce6-b7c8-4d3bee95d249
-- title:
--   Distribution
-- statement:
--   Definitions and structural lemmas for Distribution, from gdahia and contributors (gdahia/komlos; see pinned Apache-2.0 LICENSE and source headers)'s pinned Komlós conjecture with constant 36 and Beck-Fiala bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Komlos
open Finsupp Finset
variable {E : Type*}
noncomputable def mass (P : E →₀ ℝ) : ℝ := P.sum fun _ r ↦ r
noncomputable def mean [AddCommGroup E] [Module ℝ E] (P : E →₀ ℝ) : E := P.sum fun x r ↦ r • x
structure IsDist (P : E →₀ ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ P x
  mass_eq : mass P = 1
end Komlos


