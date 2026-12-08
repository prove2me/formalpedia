-- Prove2me | solution 3 for Erdos274.PrimeOrder.primesBelow_nineteen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:15.446589+00:00
-- url     : https://prove2.me/submissions/f3ceb9ca-83db-4d2f-96b5-f9e061a21ae0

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Nat.primesBelow; first | rfl | ring | abel | norm_num | simp_all | grind)
