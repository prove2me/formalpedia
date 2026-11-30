-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.derivOp_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:16:38.239136+00:00
-- url     : https://prove2.me/submissions/0c91a3d0-d616-421f-bf38-ee680a288a37

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Theorems.hex_8e.hex_c1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_hasDerivAt_orbit_smul
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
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
    {u : G → E} (hu : Continuous u) (hus : ∀ g, h.IsSmoothVector π (u g)) (X : 𝔤)
    (hdu : Continuous fun g => h.derivOp π X (u g))
    (hz : h.IsSmoothVector π (∫ g, f g • u g ∂μ)) :
    h.derivOp π X (∫ g, f g • u g ∂μ) = ∫ g, f g • h.derivOp π X (u g) ∂μ := by
  have := secondCountableTopology_subgroup_units G
  have hfc := hf.continuous h
  have hint : Integrable (fun g => f g • u g) μ :=
    (hfc.smul hu).integrable_of_hasCompactSupport hf.2.smul_right
  set F : ℝ → G → E := fun t g => f g • π (h.expG (t • X)) (u g) with hF
  set F' : ℝ → G → E := fun t g => f g • π (h.expG (t • X)) (h.derivOp π X (u g)) with hF'
  have hcontF : ∀ t, Continuous (F t) := fun t =>
    hfc.smul ((π (h.expG (t • X))).continuous.comp hu)
  have hcontF' : ∀ t, Continuous (F' t) := fun t =>
    hfc.smul ((π (h.expG (t • X))).continuous.comp hdu)
  have hbound_int : Integrable (fun g => ‖f g‖ * ‖h.derivOp π X (u g)‖) μ :=
    ((continuous_norm.comp hfc).mul (continuous_norm.comp hdu)).integrable_of_hasCompactSupport
      (hf.2.norm.mul_right)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (x₀ := 0)
    (bound := fun g => ‖f g‖ * ‖h.derivOp π X (u g)‖) (univ_mem)
    (Eventually.of_forall fun t => (hcontF t).aestronglyMeasurable)
    ((hcontF 0).integrable_of_hasCompactSupport (by
      simp only [hF]; exact hf.2.smul_right))
    (F' := F') (hcontF' 0).aestronglyMeasurable
    (Eventually.of_forall fun g t _ => by
      simp only [hF', norm_smul]
      gcongr
      calc ‖π (h.expG (t • X)) (h.derivOp π X (u g))‖
          ≤ ‖π (h.expG (t • X))‖ * ‖h.derivOp π X (u g)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖h.derivOp π X (u g)‖ := by gcongr; exact hπ _
        _ = _ := one_mul _) hbound_int
    (Eventually.of_forall fun g t _ => (h.hasDerivAt_orbit_smul π (hus g) X t).const_smul (f g))
  have e1 : (fun t : ℝ => ∫ g, F t g ∂μ) = fun t => π (h.expG (t • X)) (∫ g, f g • u g ∂μ) := by
    funext t
    rw [← (π (h.expG (t • X))).integral_comp_comm hint]
    simp [hF]
  have e2 : (∫ g, F' 0 g ∂μ) = ∫ g, f g • h.derivOp π X (u g) ∂μ := by
    simp [hF']
  rw [e1, e2] at key
  exact (h.hasDerivAt_derivOp π hz X).unique key.2
end GroundTheory.Automorphic.IsExpLieAlgebra
