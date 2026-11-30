-- Prove2me | solution 1 for Dipath.covered_partwise.covered_partwise_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:33:22.733924+00:00
-- url     : https://prove2.me/submissions/56028c5b-3e81-4bf5-8312-2b5b1e49f7a0

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Theorems.hex_48.hex_a5.Thm_Dipath_covered_partwise_covered_partwise_of_covered_by_intervals
import Theorems.hex_98.hex_0d.Thm_Dipath_covered_partwise_covered_by_intervals_of_covered_partwise
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_5e.hex_fd.Thm_P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
import Theorems.hex_f8.hex_3b.Thm_P2M_SplitProperties_AuxEqualities_h__d78dd5b921d0
import Theorems.hex_3f.hex_30.Thm_P2M_SplitProperties_AuxEqualities_h__d99e40a37761
import Theorems.hex_1f.hex_64.Thm_SplitProperties_firstPart_range_interval_partial_coe
import Theorems.hex_49.hex_7f.Thm_SplitProperties_secondPart_range_partial_interval_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open covered
open Dipath.covered_partwise
namespace Dipath.covered_partwise
theorem _root_.solution (hX : X₀ ∪ X₁ = Set.univ) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k > 0) :
  Π {x₀ x₁ : X} {γ : Dipath x₀ x₁},
    ((covered_partwise hX (SplitDipath.FirstPart γ (Fraction.ofPos (Nat.succ_pos n))) (k - 1)) ∧
    (covered_partwise hX (SplitDipath.SecondPart γ (Fraction.ofPos (Nat.succ_pos n))) (n * k - 1))) →
    (covered_partwise hX γ ((n + 1) * k - 1)) := by
  rintro x₀ x₁ γ ⟨hγ_first, hγ_second⟩
  apply covered_partwise_of_covered_by_intervals
  intros i hi
  have prod_pos : (n + 1) * k > 0 := mul_pos (Nat.succ_pos n) hk
  set d' := k - 1 with d_def
  set n' := (n + 1) * k - 1 with n_def
  have hd_eq_k : d'.succ = k := by rw [d_def, ←Nat.pred_eq_sub_one, Nat.succ_pred_eq_of_pos hk]
  have h₁ : d'.succ < n'.succ := by
    rw [n_def, hd_eq_k, ←Nat.pred_eq_sub_one, Nat.succ_pred_eq_of_pos prod_pos]
    nth_rewrite 1 [←one_mul k]
    exact (mul_lt_mul_iff_of_pos_right hk).mpr (by linarith)

  have : Fraction (Nat.succ_pos n') (le_of_lt h₁) = Fraction.ofPos (Nat.succ_pos n) := by
    apply Subtype.ext
    rw [Fraction.Fraction_coe, Fraction.ofPos_coe, hd_eq_k]
    have hn'_succ : n'.succ = (n + 1) * k := by
      rw [n_def, ← Nat.pred_eq_sub_one, Nat.succ_pred_eq_of_pos prod_pos]
    rw [hn'_succ]
    push_cast
    have hk_real : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
    field_simp
    <;> ring

  have h₃ : (n' : ℝ) - (d' : ℝ) = (↑(n * k - 1) : ℝ) + 1 := by
    rw [←Nat.cast_sub (le_of_lt $ Nat.lt_of_succ_lt_succ h₁), ←Nat.cast_succ, ← Nat.pred_eq_sub_one]
    rw [Nat.succ_pred_eq_of_pos (Nat.mul_pos hn hk), n_def, d_def, Nat.sub_sub, add_comm 1 (k-1)]
    rw [Nat.add_one (k-1), Nat.sub_one k, Nat.succ_pred_eq_of_pos hk, add_mul, one_mul]
    rw [Nat.add_sub_assoc (le_refl k), Nat.sub_self]
    rfl

  by_cases h : i < k
  · -- Use the covering of the first part of γ
    have h₂ : i < d'.succ := by
      rw [d_def, ←Nat.pred_eq_sub_one, Nat.succ_pred_eq_of_pos hk]
      exact h
    rw [←SplitProperties.firstPart_range_interval_partial_coe γ h₁ h₂]
    convert (covered_by_intervals_of_covered_partwise (k-1) hγ_first i (by linarith))
  · push_neg at h
    set i' := i - d'.succ with i_def
    have h₂ : i' < n' - d' := by
      rw [i_def, ←Nat.succ_sub_succ n' d']
      have : d'.succ ≤ i := hd_eq_k.symm ▸ h
      apply (tsub_lt_tsub_iff_right this).mpr _
      exact hi
    have : i = i' + d'.succ := by
      rw [i_def, Nat.sub_add_cancel]
      exact hd_eq_k.symm ▸ h
    rw [this]
    have : i - k < n * k - 1 + 1 := by
      have hnk : 1 ≤ n * k := mul_pos hn hk
      have hprod : (n + 1) * k = n * k + k := by rw [add_mul, one_mul]
      omega

    rw [←SplitProperties.secondPart_range_partial_interval_coe γ h₁ h₂]
    convert (covered_by_intervals_of_covered_partwise (n * k - 1) hγ_second (i - k) this)
end Dipath.covered_partwise
