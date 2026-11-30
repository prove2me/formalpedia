-- Prove2me | solution 1 for Egrs75.Finish.not_badAt_above_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T17:40:21.758346+00:00
-- url     : https://prove2.me/submissions/8c532a05-32ef-4a1d-9bf3-87fdc6058fcb

module
public import Definitions.hex_7d.hex_90.Def_LeanPool_Egrs75_DigitVector
public import Definitions.hex_0a.hex_76.Def_LeanPool_Egrs75_DigitAtToolkit
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Definitions.hex_8b.hex_22.Def_LeanPool_Egrs75_ClearingHigh
public import Definitions.hex_2d.hex_d9.Def_LeanPool_Egrs75_MuFinish
public import Definitions.hex_12.hex_63.Def_LeanPool_Egrs75_Reduction
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_c7.hex_bf.Def_LeanPool_Egrs75_BadPrefixRoute
public import Theorems.hex_64.hex_cd.Thm_Egrs75_RepairDV_digit_good_above_top


set_option autoImplicit true
@[expose] public section
public section
open Egrs75 Egrs75.Finish
open Nat
open Finset
open Egrs75
open Egrs75.LeafInduction
open Egrs75.RepairDV
open Egrs75.RepairPaperfaithful
open Egrs75.Probe
namespace Egrs75.Finish
theorem _root_.solution {q n i : ℕ} (hq : 1 < q) (hbad : 0 < badCountQ q n)
    (hi : topBadIndex q n < i) : ¬ BadAt q i n := by
  unfold BadAt digitAt
  have := digit_good_above_top hq hbad hi
  omega
end Egrs75.Finish
