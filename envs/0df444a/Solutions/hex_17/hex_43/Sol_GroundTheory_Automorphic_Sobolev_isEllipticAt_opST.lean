-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.isEllipticAt_opST
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:33:00.404956+00:00
-- url     : https://prove2.me/submissions/2fc9bd4c-298b-4377-9843-a76695b7d15a

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Theorems.hex_e5.hex_61.Thm_GroundTheory_Automorphic_Sobolev_isEllipticAt_opS
import Theorems.hex_6a.hex_61.Thm_GroundTheory_Automorphic_Sobolev_isLocal_comm
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_e6.hex_26.Thm_GroundTheory_Automorphic_Sobolev_comm_apply
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_e4.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_hasOrder_comm_iteratedLineDeriv
import Theorems.hex_b1.hex_62.Thm_GroundTheory_Automorphic_Sobolev_isLocal_iteratedLineDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {m : ℕ} (A : Finset (Fin n → ℕ))
    (b : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hA : ∀ α ∈ A, mabs α ≤ m)
    (y : EuclideanSpace ℝ (Fin n))
    (hsymb : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      ∑ α ∈ A with mabs α = m, b α y * (mpow α ξ : ℂ) ≠ 0) :
    IsEllipticAt (opST A b) m y := by
  classical
  set b' : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := fun α ↦ ((-1 : ℂ) ^ mabs α) • b α
  have hS : IsEllipticAt (opS A b') m y := by
    refine isEllipticAt_opS A b' hA y fun ξ hξ ↦ ?_
    have e : ∑ α ∈ A with mabs α = m, b' α y * (mpow α ξ : ℂ) =
        (-1 : ℂ) ^ m * ∑ α ∈ A with mabs α = m, b α y * (mpow α ξ : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      simp only [b', smul_apply, smul_eq_mul]
      rw [(Finset.mem_filter.1 hα).2]
      ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hsymb ξ hξ)
  have e : opST A b = opS A b' + ∑ α ∈ A, ((-1 : ℂ) ^ mabs α) •
      comm (iteratedLineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) (mdir α ∘ Fin.rev)) (b α) := by
    rw [opST, opS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ext1 u
    simp only [b', add_apply, smul_apply, ContinuousLinearMap.comp_apply, comm_apply]
    rw [show (((-1 : ℂ) ^ mabs α • b α : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
        EuclideanSpace ℝ (Fin n) → ℂ) = (-1 : ℂ) ^ mabs α • (b α : EuclideanSpace ℝ (Fin n) → ℂ) from rfl,
      smulLeftCLM_smul (b α).hasTemperateGrowth, smul_apply]
    rw [← smul_add]
    congr 1
    abel
  rw [e]
  refine hS.add ?_ ?_
  · refine HasOrder.sum _ fun α hα ↦ ?_
    refine ((hasOrder_comm_iteratedLineDeriv _ (b α)).smul _).mono ?_
    have := hA α hα
    have : (mabs α : ℝ) ≤ m := by exact_mod_cast this
    linarith
  · exact IsLocal.sum _ fun α _ ↦ (isLocal_comm (isLocal_iteratedLineDeriv _) _).smul _
end GroundTheory.Automorphic.Sobolev
