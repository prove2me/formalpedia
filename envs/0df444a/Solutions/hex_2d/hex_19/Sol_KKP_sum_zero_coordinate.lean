-- Prove2me | solution 1 for KKP.sum_zero_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:48:42.706779+00:00
-- url     : https://prove2.me/submissions/d9d0705d-b0ea-4f3f-b313-979cf05e1019

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) (t : ℝ) :
    (∑ a : Fin s, if a.val = 0 then t else 0) = t := by
  let a₀ : Fin s := ⟨0, hs⟩
  have heq (a : Fin s) : (a.val = 0) ↔ a = a₀ := by
    constructor
    · intro h; exact Fin.ext h
    · intro h; subst a; rfl
  simp only [heq]
  simp
end KKP
