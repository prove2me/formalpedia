-- Prove2me | solution 1 for MomentComparison.cubeAverage_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T10:18:29.195222+00:00
-- url     : https://prove2.me/submissions/48333a20-810c-40f3-a013-1678c8061801

module
public import Definitions.hex_ed.hex_88.Def_MomentComparison_Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Definitions.hex_ed.hex_88.Def_MomentComparison_Basic
import all Definitions.hex_ed.hex_88.Def_MomentComparison_Basic
public import Definitions.hex_26.hex_f0.Def_MomentComparison_Walsh
public import Theorems.hex_35.hex_56.Thm_MomentComparison_walsh_empty
public import Theorems.hex_4e.hex_6b.Thm_MomentComparison_cubeSign_mul_self
attribute [local simp] MomentComparison.walsh_empty
attribute [local simp] MomentComparison.cubeSign_mul_self

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators symmDiff
open MomentComparison
open Finset
namespace MomentComparison
theorem _root_.solution {n : ℕ} (c : ℝ) :
    cubeAverage (fun _ : Cube n => c) = c := by
  unfold cubeAverage
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by positivity)
end MomentComparison
