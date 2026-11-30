-- Prove2me | solution 1 for Komlos.gridZ_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:41:57.638263+00:00
-- url     : https://prove2.me/submissions/2216189b-ef7c-458c-90e1-3f64c5629710

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Theorems.hex_7d.hex_ac.Thm_Komlos_cast_gridM
public import Theorems.hex_35.hex_2b.Thm_Komlos_sum_tent_sq


set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (N : ℕ) : gridZ N = 144 * (N : ℝ) ^ 3 + 2 * N := by
  have := sum_tent_sq (gridM N)
  rw [← gridZ, cast_gridM] at this
  linarith
end Komlos
