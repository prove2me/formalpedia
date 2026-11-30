-- Prove2me | Definitions.hex_04.hex_76.Def_Komlos_Grid
-- name    : Komlos_Grid
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T09:30:49.551466+00:00
-- url     : https://prove2.me/theorems/04760718-20d6-4f2b-8fc3-d6cc1ebf8b5d
-- title:
--   Grid
-- statement:
--   Definitions and structural lemmas for Grid, from gdahia and contributors (gdahia/komlos; see pinned Apache-2.0 LICENSE and source headers)'s pinned Komlós conjecture with constant 36 and Beck-Fiala bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Komlos
open Finset
def gridM (N : ℕ) : ℕ := 6 * N
noncomputable def gridZ (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(gridM N : ℤ)) (gridM N), tent (gridM N) j ^ 2
noncomputable def gridF (N : ℕ) (j : ℤ) : ℝ := tent (gridM N) j / Real.sqrt (gridZ N)
end Komlos


