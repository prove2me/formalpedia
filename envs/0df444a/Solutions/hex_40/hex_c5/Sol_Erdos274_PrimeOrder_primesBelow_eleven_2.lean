-- Prove2me | solution 2 for Erdos274.PrimeOrder.primesBelow_eleven
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:21.720809+00:00
-- url     : https://prove2.me/submissions/ac20a970-69ca-4ec3-b4a4-04482461b6fa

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
theorem solution : Nat.primesBelow 11 = {2, 3, 5, 7} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
