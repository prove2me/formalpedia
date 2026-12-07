-- Prove2me | solution 2 for CriticalPortraits.card_kSubsets
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:21.973496+00:00
-- url     : https://prove2.me/submissions/71a45cf9-2696-4fcc-9ec2-089c09ea36c2

module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Finset
public import Definitions.hex_1c.hex_d7.Def_LeanPool_CriticalPortraits_Core
set_option autoImplicit true
@[expose] public section
public section
open CriticalPortraits
open Finset
theorem solution (N k : ℕ) [NeZero N] :
    Fintype.card {S : Finset (ZMod N) // S.card = k} = N.choose k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
