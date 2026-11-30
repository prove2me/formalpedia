-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.derivOp_integrated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:33:44.517209+00:00
-- url     : https://prove2.me/submissions/ecf5cd23-4411-4dac-925f-6b5635fb44bc

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Theorems.hex_05.hex_e5.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_contDiff_testDeriv_exp
import Theorems.hex_dc.hex_d0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_map_expG_integrated
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_78.hex_a6.Thm_GroundTheory_Automorphic_BanachRep_continuous_orbit
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_23.hex_77.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsSmoothContinuous_hasDerivAt
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_0c.hex_31.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_continuous_iteratedFDeriv_param
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_f9.hex_a0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_integrated
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_a4.hex_79.Thm_GroundTheory_Automorphic_secondCountableTopology_subgroup_units
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_smoothMap
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory NormedSpace Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (π : BanachRep G E)
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts μ]
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (hπ : ∀ g, ‖π g‖ ≤ 1) {f : G → ℂ} (hf : h.IsTestFunction f)
    (x : E) (X : 𝔤) :
    h.derivOp π X (π.integrated μ f x) = π.integrated μ (h.testDeriv X f) x := by
  have := secondCountableTopology_subgroup_units G
  have hz := h.isSmoothVector_integrated π μ hf x
  set ψ : ℝ → G → ℂ := fun s g => f (h.expG (-(s • X)) * g) with hψ
  set D : ℝ → G → ℂ := fun t g => deriv (fun s => ψ s g) t with hD
  have hψs : ∀ g, ContDiff ℝ ∞ (fun s => ψ s g) := fun g => by
    have e : (fun s => ψ s g) = (fun q : ℝ × 𝔤 => f (h.expG (-(q.1 • X)) * (g * h.expG q.2))) ∘
        (fun s : ℝ => (s, (0 : 𝔤))) := by
      funext s; simp [hψ]
    rw [e]
    exact (h.contDiff_testDeriv_exp hf X g).comp (contDiff_id.prodMk contDiff_const)
  have hDcont : Continuous (fun p : ℝ × G => D p.1 p.2) := by
    have hc := h.continuous_iteratedFDeriv_param ψ (fun g₀ => by
      simpa [hψ] using h.contDiff_testDeriv_exp hf X g₀) 1
    have e : (fun p : ℝ × G => D p.1 p.2) =
        fun p => iteratedFDeriv ℝ 1 (fun s => ψ s p.2) p.1 (fun _ => 1) := by
      funext p
      rw [iteratedFDeriv_one_apply]
      rfl
    rw [e]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ) ℂ (fun _ => (1 : ℝ))).continuous.comp hc

  set K' : Set G := (fun p : ℝ × G => h.expG (p.1 • X) * p.2) '' (Icc (-1) 1 ×ˢ tsupport f) with hK'
  have hK'c : IsCompact K' :=
    (isCompact_Icc.prod hf.2).image ((h.continuous_expG.comp (continuous_fst.smul continuous_const)).mul
      continuous_snd)
  have hDzero : ∀ t ∈ ball (0 : ℝ) 1, ∀ g ∉ K', D t g = 0 := by
    intro t ht g hg
    have hopen : IsOpen (ball (0 : ℝ) 1) := isOpen_ball
    have hev : ∀ᶠ s in 𝓝 t, ψ s g = 0 := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      show f (h.expG (-(s • X)) * g) = 0
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      apply hg
      refine ⟨(s, h.expG (-(s • X)) * g), ⟨?_, hmem⟩, ?_⟩
      · rw [mem_ball, Real.dist_eq, sub_zero] at hs
        exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
      · simp [expG_neg]
    show deriv _ t = 0
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ)) hev]
    simp
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hK'c).exists_bound_of_continuousOn
    (f := fun p : ℝ × G => D p.1 p.2) hDcont.continuousOn
  set F : ℝ → G → E := fun t g => ψ t g • π g x with hF
  set F' : ℝ → G → E := fun t g => D t g • π g x with hF'
  have hcontF : ∀ t, Continuous (F t) := fun t =>
    (hf.continuous h |>.comp ((h.continuous_expG.comp continuous_const).mul continuous_id)).smul
      (π.continuous_orbit x)
  have hbound : Integrable (K'.indicator fun _ => M * ‖x‖) μ :=
    (integrable_indicator_iff hK'c.measurableSet).2 (integrableOn_const hK'c.measure_lt_top.ne)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (x₀ := 0)
    (bound := K'.indicator fun _ => M * ‖x‖) (ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t => (hcontF t).aestronglyMeasurable)
    ((hcontF 0).integrable_of_hasCompactSupport (by
      simp only [hF, hψ, zero_smul, neg_zero, expG_zero, one_mul]
      exact hf.2.smul_right))
    (F' := F') ((hDcont.comp (continuous_const.prodMk continuous_id)).smul
      (π.continuous_orbit x)).aestronglyMeasurable
    (Eventually.of_forall fun g t ht => by
      simp only [hF', norm_smul]
      by_cases hg : g ∈ K'
      · rw [indicator_of_mem hg]
        have h1 : ‖D t g‖ ≤ M := hM (t, g) ⟨⟨by
          rw [mem_ball, Real.dist_eq, sub_zero] at ht
          linarith [neg_abs_le t], by
          rw [mem_ball, Real.dist_eq, sub_zero] at ht
          linarith [le_abs_self t]⟩, hg⟩
        have h2 : ‖π g x‖ ≤ ‖x‖ := by
          calc ‖π g x‖ ≤ ‖π g‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * ‖x‖ := by gcongr; exact hπ _
            _ = ‖x‖ := one_mul _
        exact mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)
      · rw [indicator_of_notMem hg, hDzero t ht g hg, norm_zero, zero_mul])
    hbound
    (Eventually.of_forall fun g t _ =>
      ((hψs g).differentiable (by simp) t).hasDerivAt.smul_const (π g x))
  have e1 : (fun t : ℝ => ∫ g, F t g ∂μ) = fun t => π (h.expG (t • X)) (π.integrated μ f x) := by
    funext t
    rw [h.map_expG_integrated π μ hf x]
  rw [e1] at key
  exact (h.hasDerivAt_derivOp π hz X).unique key.2
end GroundTheory.Automorphic.IsExpLieAlgebra
