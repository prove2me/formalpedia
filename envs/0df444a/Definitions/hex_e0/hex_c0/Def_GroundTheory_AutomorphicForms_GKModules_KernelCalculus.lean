-- Prove2me | Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
-- name    : GroundTheory_AutomorphicForms_GKModules_KernelCalculus
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T05:34:53.488245+00:00
-- url     : https://prove2.me/theorems/e0c0e914-7383-59ca-bef1-e86b088bb72a
-- title:
--   Kernel Calculus
-- statement:
--   Definitions and structural lemmas for Kernel Calculus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean

import Mathlib
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_2b.hex_a6.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_contDiff_comp_expG_mul_expG
import Theorems.hex_0c.hex_31.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_continuous_iteratedFDeriv_param
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_00.hex_41.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_hasCompactSupport_convDeriv
import Theorems.hex_94.hex_f7.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothFun_comp_inv
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_4b.hex_02.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_neg
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_0f.hex_95.Thm_GroundTheory_Automorphic_Sobolev_OpBound_neg
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_8c.hex_17.Thm_GroundTheory_Automorphic_contDiff_integral_of_iteratedFDeriv
import Theorems.hex_a4.hex_79.Thm_GroundTheory_Automorphic_secondCountableTopology_subgroup_units
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
namespace GroundTheory.Automorphic
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
namespace IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable {h} in

theorem IsTestFunction.convDeriv {γ : G → ℂ} (hγ : h.IsTestFunction γ) (X : 𝔤) :
    h.IsTestFunction (h.convDeriv X γ) := by
  refine ⟨?_, hasCompactSupport_convDeriv hγ.2 X⟩
  let _ := h.chartedSpace
  have := h.lieGroup ∞
  have h1 : h.IsSmoothFun (h.rightDeriv X fun z : G => γ z⁻¹) :=
    h.isSmoothFun_rightDeriv (isSmoothFun_comp_inv hγ.1) X
  exact ContMDiff.comp (I' := 𝓘(ℝ, 𝔤)) h1 (contMDiff_inv 𝓘(ℝ, 𝔤) ∞)
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
theorem integral_mul_left_kernel (Ψ γ : G → ℂ) (a : G) :
    ∫ y, Ψ (a * y) * γ y ∂μ = ∫ y, Ψ y * γ (a⁻¹ * y) ∂μ := by
  calc ∫ y, Ψ (a * y) * γ y ∂μ = ∫ y, (fun y => Ψ y * γ (a⁻¹ * y)) (a * y) ∂μ := by
        congr 1; funext y; simp
    _ = ∫ y, Ψ y * γ (a⁻¹ * y) ∂μ := integral_mul_left_eq_self (μ := μ) (fun y => Ψ y * γ (a⁻¹ * y)) a
theorem isSmoothFun_integral_mul {Ψ : G → ℂ} (hΨ : Continuous Ψ) {γ : G → ℂ}
    (hγ : h.IsTestFunction γ) : h.IsSmoothFun (fun g => ∫ y, Ψ (g * y) * γ y ∂μ) := by
  have := secondCountableTopology_subgroup_units G
  rw [isSmoothFun_iff]
  intro g₀
  set F : 𝔤 → G → ℂ := fun Y y => γ (h.expG (-Y) * (g₀⁻¹ * y)) * Ψ y with hFdef
  have hexp : (fun Y : 𝔤 => ∫ y, Ψ (g₀ * h.expG Y * y) * γ y ∂μ) = fun Y => ∫ y, F Y y ∂μ := by
    funext Y
    rw [integral_mul_left_kernel]
    congr 1; funext y
    simp only [hFdef, h.expG_neg, mul_inv_rev, mul_assoc]
    ring
  show ContDiff ℝ ∞ (fun Y : 𝔤 => ∫ y, Ψ (g₀ * h.expG Y * y) * γ y ∂μ)
  rw [hexp]
  set ψ : 𝔤 → G → ℂ := fun Y y => γ (h.expG (-Y) * (g₀⁻¹ * y)) with hψdef
  have hψ : ∀ g₁ : G, ContDiff ℝ ∞ (fun q : 𝔤 × 𝔤 => ψ q.1 (g₁ * h.expG q.2)) := by
    intro g₁
    have := h.contDiff_comp_expG_mul_expG hγ.1 (contDiff_fst.neg) (g₀⁻¹ * g₁) contDiff_snd
    simpa [hψdef, mul_assoc] using this
  have hψY : ∀ y : G, ContDiff ℝ ∞ (fun Y => ψ Y y) := by
    intro y
    have := h.contDiff_comp_expG_mul_expG hγ.1 (contDiff_id.neg) (g₀⁻¹ * y)
      (contDiff_const (c := (0 : 𝔤)))
    simpa [hψdef] using this
  set Lw : G → ℂ →L[ℝ] ℂ := fun y => (ContinuousLinearMap.lsmul ℝ ℂ).flip (Ψ y) with hLw
  have hLwc : Continuous Lw := (ContinuousLinearMap.continuous _).comp hΨ
  have hFL : ∀ y, (fun Y => F Y y) = Lw y ∘ fun Y => ψ Y y := by
    intro y; funext Y; simp [hFdef, hLw, hψdef]
  have hiter : ∀ (k : ℕ) (Y : 𝔤) (y : G), ParamIntegral.iter F k Y y =
      (Lw y).compContinuousMultilinearMap (iteratedFDeriv ℝ k (fun Y => ψ Y y) Y) := by
    intro k Y y
    rw [ParamIntegral.iter, hFL y]
    exact (Lw y).iteratedFDeriv_comp_left (hψY y).contDiffAt (by exact_mod_cast le_top)
  refine contDiff_integral_of_iteratedFDeriv F (fun y => ?_) (fun k => ?_) (fun Y₀ => ?_)
  · rw [hFL y]; exact (Lw y).contDiff.comp (hψY y)
  · simp_rw [hiter]
    have hc := h.continuous_iteratedFDeriv_param ψ hψ k
    have hB := ContinuousLinearMap.continuous₂ (𝕜 := ℝ) (E := ℂ →L[ℝ] ℂ)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin k => 𝔤) ℂ)
      (G := ContinuousMultilinearMap ℝ (fun _ : Fin k => 𝔤) ℂ)
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => 𝔤) ℂ ℂ)
    exact hB.comp ((hLwc.comp continuous_snd).prodMk hc)
  · refine ⟨closedBall Y₀ 1, closedBall_mem_nhds Y₀ one_pos,
      (fun p : 𝔤 × G => g₀ * (h.expG p.1 * p.2)) '' (closedBall Y₀ 1 ×ˢ tsupport γ), ?_, ?_⟩
    · exact ((isCompact_closedBall Y₀ 1).prod hγ.2).image
        (continuous_const.mul ((h.continuous_expG.comp continuous_fst).mul continuous_snd))
    · intro Y hY y hy
      simp only [hFdef]
      by_contra hne
      apply hy
      refine ⟨(Y, h.expG (-Y) * (g₀⁻¹ * y)), ⟨hY, subset_tsupport γ ?_⟩, ?_⟩
      · intro h0; apply hne; simp [h0]
      · simp [h.expG_neg]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (π : BanachRep G E)
end IsExpLieAlgebra
end GroundTheory.Automorphic


