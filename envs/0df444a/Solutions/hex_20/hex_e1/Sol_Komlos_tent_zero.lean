-- Prove2me | solution 1 for Komlos.tent_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:38:17.509375+00:00
-- url     : https://prove2.me/submissions/e3699a73-7753-4be6-8315-32afead4a90a

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
attribute [local simp] Komlos.tent_neg

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) : tent M 0 = M := by simp [tent]
end Komlos
