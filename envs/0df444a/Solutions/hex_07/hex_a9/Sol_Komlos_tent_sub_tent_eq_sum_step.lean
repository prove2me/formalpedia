-- Prove2me | solution 1 for Komlos.tent_sub_tent_eq_sum_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:18:25.080996+00:00
-- url     : https://prove2.me/submissions/175ae57e-d4e6-4528-9d2a-77f0ce5c5836

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M k : ℕ) (j : ℤ) :
    tent M j - tent M (j - k) = ∑ i ∈ range k, step M (j - i) := by
  simpa [step, sub_sub] using (sum_range_sub' (fun i : ℕ ↦ tent M (j - i)) k).symm
end Komlos
