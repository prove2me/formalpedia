-- Prove2me | solution 1 for BooleanIsoperimetry.CascadeInterleaves.right_le_cube
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:45:01.396493+00:00
-- url     : https://prove2.me/submissions/8fa053a4-5ee3-48d8-95ac-56b6820ed44f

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
public import Theorems.hex_59.hex_55.Thm_BooleanIsoperimetry_CascadeInterleaves_cascade
public import Theorems.hex_66.hex_ee.Thm_BooleanIsoperimetry_cascade_q_le


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open BooleanIsoperimetry
namespace BooleanIsoperimetry
namespace CascadeInterleaves
theorem _root_.solution {n p q a b : ℕ}
    (h_inter : CascadeInterleaves n p q a b) :
    q ≤ 2 ^ n :=
  cascade_q_le h_inter.cascade
end CascadeInterleaves
end BooleanIsoperimetry
