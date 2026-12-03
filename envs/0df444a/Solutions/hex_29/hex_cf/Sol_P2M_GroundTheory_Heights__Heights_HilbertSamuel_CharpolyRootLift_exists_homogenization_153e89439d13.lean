-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_homogenization_153e89439d13
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:30:12.540149+00:00
-- url     : https://prove2.me/submissions/75f8d3d5-6e89-4a8f-a1f1-d9ba81c49d3f

import Mathlib
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
import Definitions.hex_2d.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCharpolyRootLift
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_6e.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormCharpoly_aeval_mul_of_isHomogeneous_c305346db182
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
theorem _root_.solution {ι : Type*} (a : ι) (G : MvPolynomial ι ℚ) :
    ∃ (d : ℕ) (F : MvPolynomial ι ℚ), F.IsHomogeneous d ∧
      ∀ (K : Type) [Field K] [CharZero K] (y : ι → K), y a ≠ 0 →
        aeval y F = y a ^ d * aeval (fun k => y k / y a) G := by
  classical
  refine ⟨G.totalDegree, ∑ i ∈ Finset.range (G.totalDegree + 1),
    homogeneousComponent i G * X a ^ (G.totalDegree - i), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun i hi => ?_
    have hi' : i ≤ G.totalDegree := by simp at hi; omega
    have := (homogeneousComponent_isHomogeneous i G).mul (isHomogeneous_X_pow a (G.totalDegree - i))
    rwa [Nat.add_sub_cancel' hi'] at this
  · intro K _ _ y hy
    have hG : aeval (fun k => y k / y a) G = ∑ i ∈ Finset.range (G.totalDegree + 1),
        aeval (fun k => y k / y a) (homogeneousComponent i G) := by
      conv_lhs => rw [← sum_homogeneousComponent G]
      rw [map_sum]
    rw [hG]
    simp only [map_sum, map_mul, map_pow, aeval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ G.totalDegree := by simp at hi; omega
    have hyy : (fun k => y k / y a) = fun k => (y a)⁻¹ * y k := by
      funext k; rw [div_eq_inv_mul]
    rw [hyy, FibreNormCharpoly.aeval_mul_of_isHomogeneous (homogeneousComponent_isHomogeneous i G),
      pow_sub₀ _ hy hi', inv_pow]
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
