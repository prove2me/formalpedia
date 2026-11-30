-- Prove2me | solution 1 for BooleanIsoperimetry.cascade_right_window_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:44:50.721119+00:00
-- url     : https://prove2.me/submissions/dbe3b9ac-3980-4c7a-9b60-4a1258d719e3

module
public import Definitions.hex_36.hex_90.Def_LeanPool_BooleanIsoperimetry_Macaulay
public import Definitions.hex_91.hex_50.Def_LeanPool_BooleanIsoperimetry_Shadow
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_80.hex_af.Def_LeanPool_BooleanIsoperimetry_Harper
public import Theorems.hex_20.hex_35.Thm_BooleanIsoperimetry_cascade_split_add


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open BooleanIsoperimetry
namespace BooleanIsoperimetry
theorem _root_.solution {N a b p q : ℕ}
    (hcasc : CascadeSplit N (a + b) p q) (hap : a ≤ p) :
    q ≤ b ∧ p - a = b - q := by
  have hsum : p + q = a + b := cascade_split_add hcasc
  omega
end BooleanIsoperimetry
