-- Prove2me | solution 1 for PositivityTheory.RgDs.K.equivariant_section_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:59:52.225557+00:00
-- url     : https://prove2.me/submissions/5ee24934-8d33-4281-84d5-e527f3622979

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_cc.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_RhoRepresentations_EquivSection
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.RgDs PositivityTheory.RgDs.K
namespace PositivityTheory.RgDs.K
theorem _root_.solution : EquivSection := by
  intro G _ _ _ _ _ _ _ A S _ _ _ _ _ _ ρ σ hρ1 hρm hρc hσ1 hσm hσc f hf hfe
  obtain ⟨s0, hs0⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hs0y : ∀ y, f (s0 y) = y := fun y => by
    simpa using congrArg (fun T : S →ₗ[ℂ] S => T y) hs0
  have hσmul : ∀ a b y, σ (a * b) y = σ a (σ b y) := fun a b y => by rw [hσm]; rfl
  have hρmul : ∀ a b x, ρ (a * b) x = ρ a (ρ b x) := fun a b x => by rw [hρm]; rfl
  have hσinv : ∀ g y, σ g (σ g⁻¹ y) = y := fun g y => by
    rw [← hσmul, mul_inv_cancel, hσ1]; rfl
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure G, μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  let F : S → G → A := fun y g => ρ g (s0 (σ g⁻¹ y))
  have hFc : ∀ y, Continuous (F y) := fun y =>
    hρc.clm_apply ((LinearMap.continuous_of_finiteDimensional s0).comp ((hσc y).comp continuous_inv))
  have hFi : ∀ y, Integrable (F y) μ := fun y =>
    integrableOn_univ.mp ((hFc y).continuousOn.integrableOn_compact isCompact_univ)
  have hFadd : ∀ x y, F (x + y) = F x + F y := fun x y => by
    funext g; simp [F]
  have hFsmul : ∀ (r : ℂ) y, F (r • y) = r • F y := fun r y => by
    funext g; simp [F]
  set c : ℝ := μ.real Set.univ with hc_def
  have hc : c ≠ 0 := by
    rw [hc_def, Measure.real]
    exact ENNReal.toReal_ne_zero.mpr ⟨isOpen_univ.measure_ne_zero μ Set.univ_nonempty, measure_ne_top μ _⟩
  let s : S →ₗ[ℂ] A :=
    { toFun := fun y => ((c : ℂ)⁻¹) • ∫ g, F y g ∂μ
      map_add' := fun x y => by
        simp only [hFadd]
        rw [Pi.add_def, integral_add (hFi x) (hFi y), smul_add]
      map_smul' := fun r y => by
        simp only [hFsmul, RingHom.id_apply]
        rw [Pi.smul_def, integral_smul, smul_comm] }
  refine ⟨s, fun y => ?_, fun h y => ?_⟩
  · let fL : A →L[ℂ] S := LinearMap.toContinuousLinearMap f
    have h1 : f (∫ g, F y g ∂μ) = ∫ g, fL (F y g) ∂μ :=
      (fL.integral_comp_comm (hFi y)).symm
    have h2 : ∀ g, fL (F y g) = y := fun g => by
      show f (ρ g (s0 (σ g⁻¹ y))) = y
      rw [hfe, hs0y, hσinv]
    show f (((c : ℂ)⁻¹) • ∫ g, F y g ∂μ) = y
    rw [map_smul, h1]
    simp only [h2, integral_const]
    rw [← hc_def, ← Complex.coe_smul, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc), one_smul]
  · have h3 : ∀ g, F (σ h y) (h * g) = ρ h (F y g) := fun g => by
      show ρ (h * g) (s0 (σ (h * g)⁻¹ (σ h y))) = ρ h (ρ g (s0 (σ g⁻¹ y)))
      rw [hρmul, mul_inv_rev, hσmul, ← hσmul h⁻¹ h, inv_mul_cancel, hσ1]; rfl
    have h4 : ∫ g, F (σ h y) g ∂μ = ρ h (∫ g, F y g ∂μ) := by
      rw [← integral_mul_left_eq_self (F (σ h y)) h]
      simp only [h3]
      exact (ρ h).integral_comp_comm (hFi y)
    show ((c : ℂ)⁻¹) • ∫ g, F (σ h y) g ∂μ = ρ h (((c : ℂ)⁻¹) • ∫ g, F y g ∂μ)
    rw [h4, map_smul]
end PositivityTheory.RgDs.K
