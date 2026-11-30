-- Prove2me | solution 1 for Auto.convex_lowerBoundSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:03:21.337481+00:00
-- url     : https://prove2.me/submissions/def1855d-1935-471d-9779-d75bcce32068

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
theorem _root_.solution {n : ℕ} (S : ℝ) (lower : ℕ → ℝ) :
    Convex ℝ (lowerBoundSet (n := n) S lower) := by
  intro y hy z hz a b ha hb hab
  rcases hy with ⟨hysum, hylower⟩
  rcases hz with ⟨hzsum, hzlower⟩
  constructor
  · calc
      (∑ i, (a • y + b • z) i) = a * (∑ i, y i) + b * (∑ i, z i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          Finset.mul_sum]
      _ = S := by rw [hysum, hzsum, ← add_mul, hab, one_mul]
  · intro I hI
    have hyI := hylower I hI
    have hzI := hzlower I hI
    calc
      lower I.card = a * lower I.card + b * lower I.card := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (∑ i ∈ I, y i) + b * (∑ i ∈ I, z i) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hyI ha) (mul_le_mul_of_nonneg_left hzI hb)
      _ = ∑ i ∈ I, (a • y + b • z) i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          Finset.mul_sum]
end Auto
