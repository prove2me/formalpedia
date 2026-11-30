-- Prove2me | solution 1 for BooleanIsoperimetry.harper_nested_g_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:59:27.715488+00:00
-- url     : https://prove2.me/submissions/76033af0-2c6f-4cbf-8c91-b0151746f60a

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
public import Theorems.hex_32.hex_ec.Thm_BooleanIsoperimetry_harper_extremal_step
public import Theorems.hex_1a.hex_69.Thm_BooleanIsoperimetry_H_ge_self
public import Theorems.hex_76.hex_42.Thm_BooleanIsoperimetry_canonical_boundaryCost_eq_H_add


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open BooleanIsoperimetry
namespace BooleanIsoperimetry
theorem _root_.solution (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : a ≤ H (n + 1) b)
    (_ : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  have hL := harper_extremal_step n ih ha hb hcasc
  rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc] at hL
  have hga : a ≤ H (n + 1) a := H_ge_self (n + 1) a ha
  have m1 : max (H (n + 1) a) b = H (n + 1) a := max_eq_left (le_trans hb_le_a hga)
  have m2 : max (H (n + 1) b) a = H (n + 1) b := max_eq_left hcase
  rw [m1, m2] at hL
  exact hL
end BooleanIsoperimetry
