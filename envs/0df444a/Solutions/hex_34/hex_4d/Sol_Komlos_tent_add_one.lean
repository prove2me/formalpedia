-- Prove2me | solution 1 for Komlos.tent_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:16:31.51844+00:00
-- url     : https://prove2.me/submissions/2de3f226-5002-4549-b88f-339ea5e9edf6

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Theorems.hex_ba.hex_2a.Thm_Komlos_tent_of_abs_le

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution {M : ℕ} {j : ℤ} (h : |j| ≤ (M : ℤ)) : tent (M + 1) j = tent M j + 1 := by
  rw [tent_of_abs_le h, tent_of_abs_le (by omega)]
  grind
end Komlos
