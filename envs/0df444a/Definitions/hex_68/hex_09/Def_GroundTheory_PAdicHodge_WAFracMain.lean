-- Prove2me | Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
-- name    : GroundTheory_PAdicHodge_WAFracMain
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:16:08.542642+00:00
-- url     : https://prove2.me/theorems/68099fff-d8b1-5486-b2d6-6bbbb1303407
-- title:
--   WAFrac Main
-- statement:
--   Definitions and structural lemmas for WAFrac Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracMain.lean

import Mathlib
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Definitions.hex_08.hex_0b.Def_GroundTheory_PAdicHodge_ExistsFactorAnn
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_91.hex_9d.Thm_GroundTheory_LocalField_WeilGroup_toGal_mk
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_b6.hex_9a.Thm_GroundTheory_PAdicHodge_ACris_inv_p_pos
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_42.hex_1c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_mul
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_5e.hex_c7.Thm_GroundTheory_PAdicHodge_Moves_mul
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_a2.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annIoc
import Theorems.hex_77.hex_9c.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annRadOf
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b1.hex_f7.Thm_GroundTheory_PAdicHodge_TeichLift_coreVal_coreOf
import Theorems.hex_62.hex_8c.Thm_GroundTheory_PAdicHodge_WABridge_inv_p_lt_radTwo
import Theorems.hex_7a.hex_5b.Thm_GroundTheory_PAdicHodge_WAEval_rootRadius_coe
import Theorems.hex_1a.hex_e8.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_mem_int
import Theorems.hex_6d.hex_7d.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_mul
import Theorems.hex_6a.hex_0f.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_one
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.WeilGroup.coe_inertiaEquiv_apply
attribute [local simp] GroundTheory.LocalField.WeilGroup.toGal_mk
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annIoc
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annRadOf
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coreVal_coreOf
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
abbrev radBig : Set.Ioo (0 : ℝ) 1 := radTwo p
def radSmall : Set.Ioc (0 : ℝ) (radBig (p := p)) :=
  ⟨(p : ℝ)⁻¹, inv_pos.2 (Nat.cast_pos.2 hp.out.pos), inv_p_lt_radTwo.le⟩
theorem coe_radSmall : ((radSmall (p := p) : Set.Ioc (0 : ℝ) _) : ℝ) = (p : ℝ)⁻¹ := rfl
def radMid : Set.Ioo (0 : ℝ) 1 :=
  ⟨((p : ℝ)⁻¹ + rhoMid p) / 2, by have := WAEval.inv_p_pos (p := p); have := (rhoMid p).2.1; positivity,
    by have := (rhoMid p).2.2; have := inv_p_lt_rhoMid (p := p); linarith⟩
theorem inv_p_lt_radMid : (p : ℝ)⁻¹ < radMid (p := p) := by
  show (p : ℝ)⁻¹ < ((p : ℝ)⁻¹ + rhoMid p) / 2; have := inv_p_lt_rhoMid (p := p); linarith
theorem radMid_lt_rhoMid : (radMid (p := p) : ℝ) < rhoMid p := by
  show ((p : ℝ)⁻¹ + rhoMid p) / 2 < rhoMid p; have := inv_p_lt_rhoMid (p := p); linarith
abbrev radRho : Set.Ioo (0 : ℝ) 1 := (𝔽).rootRadius (radMid (p := p))
theorem coe_inRad_radRho : ((inRad p (radRho (p := p)) : Set.Ioc (0 : ℝ) _) : ℝ) = radMid (p := p) :=
  congrArg Subtype.val ((𝔽).powRadius_rootRadius (radMid (p := p)))
theorem radSmall_lt_inRad :
    ((radSmall (p := p) : Set.Ioc (0 : ℝ) _) : ℝ) < ((inRad p (radRho (p := p)) : Set.Ioc (0 : ℝ) _) : ℝ) := by
  rw [coe_inRad_radRho, coe_radSmall]; exact inv_p_lt_radMid
theorem radRho_lt_radBig : ((radRho (p := p) : Set.Ioo (0 : ℝ) 1) : ℝ) < (radBig (p := p) : ℝ) := by
  show (((𝔽).rootRadius (radMid (p := p)) : Set.Ioo (0 : ℝ) 1) : ℝ) < (((𝔽).rootRadius (rhoMid p) :
    Set.Ioo (0 : ℝ) 1) : ℝ)
  rw [rootRadius_coe, rootRadius_coe]
  exact Real.rpow_lt_rpow (radMid (p := p)).2.1.le radMid_lt_rhoMid
    (inv_pos.2 (Nat.cast_pos.2 hp.out.pos))
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
def ptStab (ξ : (𝓣).int) : Subgroup Gal(PadicAlgCl p/K) where
  carrier := {σ | ∃ u : (𝓣).int, IsUnit u ∧ ((galIso σ).ψ ξ : WC p) = u * ξ}
  one_mem' := ⟨1, isUnit_one, by rw [galIso_one]; simp⟩
  mul_mem' := by
    rintro σ τ ⟨u, hu, hσ⟩ ⟨v, hv, hτ⟩
    refine ⟨⟨(galIso σ).ψ v, galIso_mem_int σ v.2⟩ * u, ?_, ?_⟩
    · refine IsUnit.mul ?_ hu
      obtain ⟨w, hw⟩ := hv.exists_right_inv
      refine isUnit_iff_exists_inv.2 ⟨⟨(galIso σ).ψ w, galIso_mem_int σ w.2⟩, Subtype.ext ?_⟩
      have := congrArg (fun x : (𝓣).int => (galIso σ).ψ (x : WC p)) hw
      simp only [Subring.coe_mul, map_mul, Subring.coe_one, map_one] at this
      simpa using this
    · show (galIso (σ * τ)).ψ (ξ : WC p) = _
      rw [galIso_mul, TeichLift.TeichIso.comp_ψ, hτ, map_mul, hσ]
      simp only [Subring.coe_mul]; ring
  inv_mem' := by
    rintro σ ⟨u, hu, hσ⟩
    have h1 := congrArg (galIso σ⁻¹).ψ hσ
    rw [← TeichLift.TeichIso.comp_ψ, ← galIso_mul, inv_mul_cancel, galIso_one, map_mul] at h1
    simp only [TeichLift.TeichIso.refl_ψ] at h1
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    refine ⟨⟨(galIso σ⁻¹).ψ w, galIso_mem_int σ⁻¹ w.2⟩, ?_, ?_⟩
    · refine isUnit_iff_exists_inv.2 ⟨⟨(galIso σ⁻¹).ψ u, galIso_mem_int σ⁻¹ u.2⟩, Subtype.ext ?_⟩
      have := congrArg (fun x : (𝓣).int => (galIso σ⁻¹).ψ (x : WC p)) (show w * u = 1 by rw [mul_comm]; exact hw)
      simp only [Subring.coe_mul, map_mul, Subring.coe_one, map_one] at this
      simpa using this
    · have hwu : ((galIso σ⁻¹).ψ w : WC p) * (galIso σ⁻¹).ψ u = 1 := by
        rw [← map_mul]
        have := congrArg (fun x : (𝓣).int => (x : WC p)) (show w * u = 1 by rw [mul_comm]; exact hw)
        simp only [Subring.coe_mul, Subring.coe_one] at this
        rw [this, map_one]
      show ((galIso σ⁻¹).ψ ξ : WC p) = (galIso σ⁻¹).ψ w * ξ
      calc ((galIso σ⁻¹).ψ ξ : WC p) = (galIso σ⁻¹).ψ w * ((galIso σ⁻¹).ψ u * (galIso σ⁻¹).ψ ξ) := by
            rw [← mul_assoc, hwu, one_mul]
        _ = (galIso σ⁻¹).ψ w * ξ := by rw [← h1]
section Main
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
theorem hσSmall : (p : ℝ)⁻¹ ≤ ((radSmall (p := p) : Set.Ioc (0 : ℝ) _) : ℝ) := le_of_eq rfl
def denSet (a b : BCrisPlus ℂ_[p] p) : Set (BCrisPlus ℂ_[p] p) := {β | ∃ γ, β * a = γ * b}
def IsDenPt (a b : BCrisPlus ℂ_[p] p) (P : (𝓣).Pt) : Prop :=
  ∀ β ∈ denSet a b, (𝓣).ξAnn (ρ0 := radBig (p := p)) (σ0 := radSmall) P.1 ∣ bcrisToAnn hσSmall β
variable {a b : BCrisPlus ℂ_[p] p}
  (hrel : ∀ σ : Gal(PadicAlgCl p/K), σ • a * b - a * σ • b =
    algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (kummerC hε hζ σ : ℚ_[p]) * periodTPlus hε * σ • b * b)
abbrev AnnS := (𝓣).Ann (radRho (p := p)) (inRad p (radRho (p := p)))
def resS : (𝓣).Ann (radBig (p := p)) radSmall →+* AnnS (p := p) :=
  (𝓣).annRes radRho_lt_radBig.le radSmall_lt_inRad.le
omit hε hζ in

def denIdealS (a b : BCrisPlus ℂ_[p] p) : Ideal (AnnS (p := p)) :=
  Ideal.span ((fun β => resS (bcrisToAnn hσSmall β)) '' denSet a b)
end Main
end WAFrac
end GroundTheory.PAdicHodge


