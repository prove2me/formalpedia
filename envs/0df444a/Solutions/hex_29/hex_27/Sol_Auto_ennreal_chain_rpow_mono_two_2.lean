-- Prove2me | solution 2 for Auto.ennreal_chain_rpow_mono_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:02:44.149737+00:00
-- url     : https://prove2.me/submissions/becaf4f5-f0b8-4e89-ac0b-67b40a609f2a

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
public import Theorems.hex_80.hex_ca.Thm_Auto_ennreal_energy_eq_ofReal
public import Theorems.hex_1b.hex_96.Thm_Auto_finite_rpow_norm_le_sqroot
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
theorem _root_.solution {B : Type*} [SeminormedAddCommGroup B]
    {J : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ) {r : ℝ} (hr : 2 ≤ r) :
    (∑ j : Fin J,
      (‖a (N j.succ) - a (N j.castSucc)‖₊ : ℝ≥0∞) ^ r) ^ r⁻¹ ≤
      (∑ j : Fin J,
        (‖a (N j.succ) - a (N j.castSucc)‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
  let d : Fin J → ℝ := fun j ↦ ‖a (N j.succ) - a (N j.castSucc)‖
  have hrpos : 0 < r := by linarith
  have hsumr : 0 ≤ ∑ j, d j ^ r :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hsumtwo : 0 ≤ ∑ j, d j ^ (2 : ℝ) :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  dsimp [d] at hsumr hsumtwo ⊢
  rw [ennreal_energy_eq_ofReal a N hrpos.le,
    ennreal_energy_eq_ofReal a N (by norm_num : (0 : ℝ) ≤ 2)]
  rw [ENNReal.ofReal_rpow_of_nonneg hsumr (inv_nonneg.mpr hrpos.le),
    ENNReal.ofReal_rpow_of_nonneg hsumtwo (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa [d, one_div] using finite_rpow_norm_le_sqroot d (fun j ↦ norm_nonneg _) hr)
end Auto
