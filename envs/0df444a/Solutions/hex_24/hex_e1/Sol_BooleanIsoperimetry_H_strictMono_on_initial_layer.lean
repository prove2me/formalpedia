-- Prove2me | solution 1 for BooleanIsoperimetry.H_strictMono_on_initial_layer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:41:21.157192+00:00
-- url     : https://prove2.me/submissions/2a97b4bf-6baf-409b-93bc-fddfb6a99b1d

module
public import Definitions.hex_7f.hex_2f.Def_LeanPool_BooleanIsoperimetry_Cascade
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Definitions.hex_36.hex_90.Def_LeanPool_BooleanIsoperimetry_Macaulay
public import Theorems.hex_c1.hex_2d.Thm_BooleanIsoperimetry_H_increment_lower_dim_sub

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open BooleanIsoperimetry
namespace BooleanIsoperimetry
theorem _root_.solution {n p : ℕ} (hp : p + 1 ≤ 2 ^ n) (hpn : p < n) :
    H n p < H n (p + 1) := by
  have h := H_increment_lower_dim_sub n p hp
  omega
end BooleanIsoperimetry
