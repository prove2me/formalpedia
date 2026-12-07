-- Prove2me | solution 2 for Erdos274.PrimeOrder.primesBelow_nineteen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:40.925538+00:00
-- url     : https://prove2.me/submissions/13f31da5-3e46-42fa-b4b4-6c3d0b4e0999

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
theorem solution : Nat.primesBelow 19 = {2, 3, 5, 7, 11, 13, 17} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
