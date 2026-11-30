-- Prove2me | solution 1 for Dipath.covered_partwise.covered_partwise_second_part_d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:33:11.218676+00:00
-- url     : https://prove2.me/submissions/16267df2-9eff-42b2-bd03-e2f0a0cbc9d3

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_48.hex_a5.Thm_Dipath_covered_partwise_covered_partwise_of_covered_by_intervals
import Theorems.hex_98.hex_0d.Thm_Dipath_covered_partwise_covered_by_intervals_of_covered_partwise
import Theorems.hex_49.hex_7f.Thm_SplitProperties_secondPart_range_partial_interval_coe


set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open covered
open Dipath.covered_partwise
namespace Dipath.covered_partwise
theorem _root_.solution (hX : X₀ ∪ X₁ = Set.univ) {n d : ℕ} (hd_n : d.succ < n.succ) :
    ∀ {x₀ x₁ : X} {γ : Dipath x₀ x₁} (_ : covered_partwise hX γ n),
    covered_partwise hX (SplitDipath.SecondPart γ $ Fraction (Nat.succ_pos n) (le_of_lt hd_n)) (n - d.succ) := by
  intros x y γ hγ
  apply covered_partwise_of_covered_by_intervals
  intros i hi
  rw [←Nat.cast_succ]
  have hi_lt_n_sub_d : i < n - d := by
    convert hi using 1
    rw [Nat.sub_succ]
    exact (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt (Nat.lt_of_succ_lt_succ hd_n))).symm
  have : i + d.succ < n + 1 := by
    rw [Nat.add_succ]
    apply Nat.succ_lt_succ
    exact lt_tsub_iff_right.mp hi_lt_n_sub_d
  have := covered_by_intervals_of_covered_partwise n hγ (i + d.succ) this
  rw [←SplitProperties.secondPart_range_partial_interval_coe γ hd_n hi_lt_n_sub_d] at this
  have h : (n-d.succ).succ = n - d := by
    rw [Nat.sub_succ]
    exact Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt (Nat.lt_of_succ_lt_succ hd_n))
  convert this <;> rw [h] <;> exact Nat.cast_sub (le_of_lt $ Nat.lt_of_succ_lt_succ hd_n)
end Dipath.covered_partwise
