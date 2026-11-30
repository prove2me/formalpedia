-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_proof_ebd0e9b97d01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:43:25.523316+00:00
-- url     : https://prove2.me/submissions/ca6d90e3-348b-4f38-8c02-2cde95d02894

import Mathlib
import Definitions.hex_b4.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockStepBound
import Definitions.hex_6c.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLatticeNested
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_69.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibre
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_c7.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockStepBound
import Theorems.hex_b4.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_relIndex_le_pow_3aacee80c678
import Theorems.hex_ea.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_pow_mul_mem_sec_d06e707291a6
import Theorems.hex_47.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_exists_finrank_sec_le_2293d64671c1
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_ea.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_exists_mul_mem_sec_one_066fe1482f6c
import Theorems.hex_61.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_sec_mono_63435055d3d0
import Theorems.hex_12.hex_c7.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_sec_one__f36437b00131
import Theorems.hex_5a.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_mul_mem_of_forall
import Theorems.hex_8d.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_sec_fg
import Theorems.hex_3a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_sec_mul_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Module
noncomputable section
open TwoBlockStepBound
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace TwoBlockStepBound
theorem _root_.solution (hRank : RankOfSections.Statement) : TwoBlockStepBound.Statement := by
  intro D Ω _ _ κ _ x B hX _ _ hsp
  set x' := matAct B x
  obtain ⟨M, hM0, hM⟩ := ChangeOfLatticeNested.exists_mul_mem_sec_one x B
  obtain ⟨R, hR0, hR⟩ := exists_finrank_sec_le hRank hX
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM0)
  refine ⟨R * Real.log M, fun a b => ?_⟩
  have hsp1 : sec ℤ x 1 ≤ sec ℤ x' 1 := by
    rw [sec_one', sec_one']
    exact hsp
  have eH : sec ℤ x (a + 1) * sec ℤ x' b = sec ℤ x a * sec ℤ x' b * sec ℤ x 1 := by
    rw [← sec_mul_sec x a 1, mul_right_comm]
  have eK : sec ℤ x a * sec ℤ x' (b + 1) = sec ℤ x a * sec ℤ x' b * sec ℤ x' 1 := by
    rw [← sec_mul_sec x' b 1, mul_assoc]
  have hKQ : sec ℤ x a * sec ℤ x' (b + 1) ≤ sec ℤ x' (a + b + 1) := by
    rw [add_assoc, ← sec_mul_sec x' a (b + 1)]
    exact mul_le_mul' (ChangeOfLattice.sec_mono hsp a) le_rfl
  have : Module.Finite ℤ (sec ℤ x a * sec ℤ x' (b + 1)) :=
    Module.Finite.iff_fg.mpr ((sec_fg x a).mul (sec_fg x' (b + 1)))
  obtain ⟨hne, hle⟩ := relIndex_le_pow (H := sec ℤ x (a + 1) * sec ℤ x' b)
    (K := sec ℤ x a * sec ℤ x' (b + 1)) hM0 (by rw [eH, eK]; exact mul_mem_of_forall hM _)
  have hMn : ((M : Ω) ^ (a + b + 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hM0.ne')
  let f := (LinearMap.mulLeft ℤ ((M : Ω) ^ (a + b + 1))).restrict (pow_mul_mem_sec hM (a + b + 1))
  have hf : Function.Injective f := fun s t hst =>
    Subtype.ext (mul_left_cancel₀ hMn (congrArg Subtype.val hst))
  have hrk : finrank ℤ (sec ℤ x a * sec ℤ x' (b + 1)) ≤ finrank ℤ (sec ℤ x (a + b + 1)) :=
    (Submodule.finrank_mono hKQ).trans (LinearMap.finrank_le_finrank_of_injective hf)
  have hpos : (0 : ℝ) ≤ twoBlockStep x x' a b :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne)
  have ht : ((a + b : ℝ) + 1) = ((a + b + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [abs_of_nonneg hpos, ht]
  unfold twoBlockStep
  calc Real.log ((sec ℤ x (a + 1) * sec ℤ x' b).toAddSubgroup.relIndex (sec ℤ x a * sec ℤ x' (b + 1)).toAddSubgroup)
      ≤ Real.log ((M ^ finrank ℤ (sec ℤ x a * sec ℤ x' (b + 1)) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hne) (by exact_mod_cast hle)
    _ = finrank ℤ (sec ℤ x a * sec ℤ x' (b + 1)) * Real.log M := by
        push_cast
        rw [Real.log_pow]
    _ ≤ finrank ℤ (sec ℤ x (a + b + 1)) * Real.log M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrk) hlogM
    _ ≤ R * ((a + b + 1 : ℕ) : ℝ) ^ D * Real.log M :=
        mul_le_mul_of_nonneg_right (hR _ (by omega)) hlogM
    _ = R * Real.log M * ((a + b + 1 : ℕ) : ℝ) ^ D := by ring
end TwoBlockStepBound
end GroundTheory.Heights₂.Heights.HilbertSamuel
