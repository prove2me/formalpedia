-- Prove2me | solution 1 for Auto.aux_symmetricExponent_mem_endpointPolytope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:10:55.337128+00:00
-- url     : https://prove2.me/submissions/13c5da44-d7b1-4bb1-a0bc-f7f59acfc745

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_36.hex_cc.Thm_Auto_exponent_polytope
public import Theorems.hex_1e.hex_59.Thm_Auto_le_card_mul_two_pow_sub
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {m : ℕ} (hm : 2 ≤ m) :
    (fun _ : Fin m ↦ (2 * m : ℝ)⁻¹) ∈ endpointPolytope m := by
  rw [exponent_polytope hm]
  constructor
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp
  · intro I hI
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : 1 ≤ I.card := by
      exact Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr hI)
    have hcardm : I.card ≤ m := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ I
    have hnat : m ≤ I.card * 2 ^ (m - I.card) :=
      le_card_mul_two_pow_sub I.card m hcard hcardm
    have hreal : (m : ℝ) ≤ (I.card : ℝ) * (2 : ℝ) ^ (m - I.card) := by
      exact_mod_cast hnat
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hdenpos : (0 : ℝ) < 2 * m := by positivity
    apply (div_le_div_iff₀ hpowpos hdenpos).mpr
    rw [show (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m - I.card) *
        (2 : ℝ) ^ (I.card + 1) by
      rw [← pow_add]
      congr 1
      omega]
    have hpowcard : (0 : ℝ) < (2 : ℝ) ^ I.card := by positivity
    have hmul : (2 : ℝ) ^ I.card * m ≤
        (2 : ℝ) ^ I.card * ((I.card : ℝ) * (2 : ℝ) ^ (m - I.card)) :=
      mul_le_mul_of_nonneg_left hreal hpowcard.le
    calc
      (2 : ℝ) ^ I.card * (2 * m) = 2 * ((2 : ℝ) ^ I.card * m) := by ring
      _ ≤ 2 * ((2 : ℝ) ^ I.card * ((I.card : ℝ) * (2 : ℝ) ^ (m - I.card))) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (I.card : ℝ) * ((2 : ℝ) ^ (m - I.card) * (2 : ℝ) ^ (I.card + 1)) := by
        rw [show (2 : ℝ) ^ (I.card + 1) = (2 : ℝ) ^ I.card * 2 by rw [pow_succ]]
        ring
end Auto
