-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_proof_974fe5fd2256
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:58:22.297579+00:00
-- url     : https://prove2.me/submissions/49b4dc83-58c4-4b8d-9c4b-162cbab2639b

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Theorems.hex_7e.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_integral_ptInner_self_a661f0a447f4
import Theorems.hex_f1.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_iSup_ratio_eq_b7278e42daee
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M
open scoped ComplexConjugate InnerProductSpace ENNReal
noncomputable section
open IntegralOfBergman
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace IntegralOfBergman
theorem _root_.solution : IntegralOfBergman.Statement := by
  intro D X _ _ _ _ _ A L W dV n V _ hV
  have := dV.isProb
  let ev : X → V →ₗ[ℂ] ℂ := fun x =>
    { toFun := fun s => (s : Fin A.n → X → ℂ) (chartIdx A x) x
      map_add' := fun s t => by simp
      map_smul' := fun r s => by simp }
  let c : InnerProductSpace.Core ℂ V := l2InnerCore W dV n V hV
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℂ V
  have hnorm : ∀ s : V, ‖s‖ ^ 2 = sectionL2NormSq W dV n s := fun s => by
    rw [@norm_sq_eq_re_inner ℂ]
    change (∫ x, ptInner W n (s : Fin A.n → X → ℂ) s x ∂dV.μ).re = _
    rw [integral_ptInner_self, Complex.ofReal_re]
  have hpt : ∀ (s : V) (x : X), ptNormSq W n (s : Fin A.n → X → ℂ) x =
      ‖ev x s‖ ^ 2 * Real.exp (-(n : ℝ) * W.φ (chartIdx A x) x) := fun s x => rfl
  have hB : ∀ x, bergman W dV V n x = ∑ a, ptNormSq W n (b a : Fin A.n → X → ℂ) x := by
    intro x
    rw [bergman]
    simp_rw [hpt, ← hnorm]
    rw [iSup_ratio_eq b (ev x) _ (Real.exp_pos _).le, Finset.sum_mul]
  simp_rw [hB]
  rw [integral_finsetSum _ fun a _ => (continuous_ptNormSq W (hV (b a).2)).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact]
  have h1 : ∀ a, ∫ x, ptNormSq W n (b a : Fin A.n → X → ℂ) x ∂dV.μ = 1 := fun a => by
    rw [← sectionL2NormSq, ← hnorm, b.orthonormal.1 a, one_pow]
  simp_rw [h1]
  simp
end IntegralOfBergman
end GroundTheory.Heights₂.Heights.HilbertSamuel
