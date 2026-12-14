-- Prove2me | solution 2 for Erdos274.PrimeOrder.piBelow_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:10.136854+00:00
-- url     : https://prove2.me/submissions/3a9d8389-9832-46b7-8e80-3f6996715eb7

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
set_option maxHeartbeats 120000
theorem solution (p : ℕ) : piBelow p = mertensProd p.primesBelow := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
