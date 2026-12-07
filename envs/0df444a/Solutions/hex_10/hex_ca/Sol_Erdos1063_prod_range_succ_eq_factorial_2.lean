-- Prove2me | solution 2 for Erdos1063.prod_range_succ_eq_factorial
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:41.811579+00:00
-- url     : https://prove2.me/submissions/b89bf67d-da81-4283-98ed-fc993e050cff

module
public import Mathlib
public import Definitions.hex_df.hex_55.Def_Erdos1063_Lower
set_option autoImplicit false
@[expose] public section
public section
open Finset
open scoped Nat
open Erdos1063
theorem solution (m : ℕ) : ∏ y ∈ Finset.range m, (y + 1) = m ! := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
