-- Prove2me | solution 1 for SumsDifferences.theta_le_two_sub_inv_lamSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:17:14.594051+00:00
-- url     : https://prove2.me/submissions/fd00dd36-9a13-4a80-ba9d-30d4f84b0cda

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Theorems.hex_55.hex_5d.Thm_SumsDifferences_one_le_of_pair_ceiling
public import Theorems.hex_88.hex_e4.Thm_SumsDifferences_theta_le_of_pair_ceiling
public import Theorems.hex_3a.hex_a6.Thm_SumsDifferences_two_mem_pairCeilingExponents
public import Theorems.hex_17.hex_11.Thm_SumsDifferences_one_le_lamSup

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
namespace SumsDifferences
theorem _root_.solution : theta ≤ 2 - 1 / lamSup := by
  have h2 : theta ≤ 2 - 1 / 2 := theta_le_of_pair_ceiling two_mem_pairCeilingExponents
  have hl := one_le_lamSup
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < 2 - theta := by linarith
  have hlt' : lamSup < 1 / (2 - theta) := by
    rw [lt_div_iff₀ hpos]
    have : 1 / lamSup > 2 - theta := by linarith
    rw [gt_iff_lt, lt_div_iff₀ (by linarith)] at this
    linarith
  obtain ⟨lam, hlam, hlam'⟩ :=
    exists_lt_of_csInf_lt ⟨2, two_mem_pairCeilingExponents⟩ hlt'
  have h := theta_le_of_pair_ceiling hlam
  have hl1 := one_le_of_pair_ceiling hlam
  have : 2 - theta < 1 / lam := by
    rw [lt_div_iff₀ (by linarith)]
    rw [lt_div_iff₀ hpos] at hlam'
    linarith
  linarith
end SumsDifferences
