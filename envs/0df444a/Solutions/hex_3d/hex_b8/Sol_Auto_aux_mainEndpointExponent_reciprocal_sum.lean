-- Prove2me | solution 1 for Auto.aux_mainEndpointExponent_reciprocal_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:14:16.192138+00:00
-- url     : https://prove2.me/submissions/5a8b6ade-b0b0-4981-a98c-d1b9b0f0f409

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
public import Theorems.hex_fc.hex_cb.Thm_Auto_endpointReciprocalVector_sum
public import Theorems.hex_8b.hex_1f.Thm_Auto_aux_mainEndpointExponent_reciprocal_eq_endpointReciprocalVector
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
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    ∑ i, (mainEndpointExponent n (π i))⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  have hreal : (∑ i, ((mainEndpointExponent n (π i))⁻¹).toReal) = 1 / 2 := by
    calc
      (∑ i, ((mainEndpointExponent n (π i))⁻¹).toReal) =
          ∑ i, endpointReciprocalVector n (π i) := by
            apply Finset.sum_congr rfl
            intro i _
            exact aux_mainEndpointExponent_reciprocal_eq_endpointReciprocalVector hn (π i)
      _ = ∑ i, endpointReciprocalVector n i := Equiv.sum_comp π _
      _ = 1 / 2 := endpointReciprocalVector_sum n (by omega)
  have hsum_top : (∑ i, (mainEndpointExponent n (π i))⁻¹) ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro i _
    rw [ENNReal.inv_ne_top]
    unfold mainEndpointExponent
    exact pow_ne_zero _ (by norm_num)
  apply (ENNReal.toReal_eq_toReal_iff' hsum_top (by norm_num)).mp
  rw [ENNReal.toReal_sum]
  · simpa using hreal
  · intro i _
    rw [ENNReal.inv_ne_top]
    unfold mainEndpointExponent
    exact pow_ne_zero _ (by norm_num)
end Auto
