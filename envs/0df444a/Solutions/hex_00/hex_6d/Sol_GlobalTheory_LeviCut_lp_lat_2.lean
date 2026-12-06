-- Prove2me | solution 2 for GlobalTheory.LeviCut.lp_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:07.640123+00:00
-- url     : https://prove2.me/submissions/ac8f5e94-df61-4c3d-bf9c-de2a377f65af

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_d4.hex_2e.Thm_GlobalTheory_LeviCut_lpBeta_apply
import Theorems.hex_fa.hex_64.Thm_GlobalTheory_LeviCut_lpT_spec
import Theorems.hex_f1.hex_9d.Thm_GlobalTheory_LeviCut_lpHw_pos
import Theorems.hex_39.hex_93.Thm_GlobalTheory_LeviCut_lp_ten_int
import Theorems.hex_3e.hex_ad.Thm_Formalism_CohomologicalDescent_LR_fock_smul_left
import Theorems.hex_bb.hex_35.Thm_Formalism_CohomologicalDescent_LR_fock_symm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_9f.hex_35.Thm_Formalism_GradedWeylDivisibility_lclosedeq_fd
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6a.hex_1c.Thm_GlobalTheory_StdDual_weylEqDualNabla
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
namespace GlobalTheory.LeviCut
theorem _root_.solution (hLat : ResLat) (p q : ℕ) (ν : Fin (p + q) → ℕ) (hν : Antitone ν) (c₁ c₂ : ℕ)
    (hc₁ : ∀ x ∈ dualWeyl ℤ p p (fun i => ν (Fin.castAdd q i)), (c₁ : ℤ) • x ∈ weyl ℤ p p le_rfl (fun i => ν (Fin.castAdd q i)))
    (hc₂ : ∀ x ∈ dualWeyl ℤ q q (fun j => ν (Fin.natAdd p j)), (c₂ : ℤ) • x ∈ weyl ℤ q q le_rfl (fun j => ν (Fin.natAdd p j)))
    (x : dualWeyl ℚ (p + q) (p + q) ν) (hx : x ∈ latV (p + q) ν (dualWeyl ℤ (p + q) (p + q) ν)) :
    ((c₁ * c₂ : ℕ) : ℤ) • lpT p q ν x ∈ latV (p + q) ν (weyl ℤ (p + q) (p + q) le_rfl ν) := by
  rw [latV, Submodule.mem_comap] at hx ⊢
  obtain ⟨f, hf, hfx⟩ := hx
  rw [GlobalTheory.StdDual.weylEqDualNabla (p + q) (p + q) le_rfl ν hν]
  refine ⟨(((c₁ * c₂ : ℕ) : ℤ) • lpT p q ν x).2, fun Q hQ => ?_⟩
  obtain ⟨g, hg, rfl⟩ := hQ
  have hgQ : intQ (p + q) (p + q) g ∈ dualWeyl ℚ (p + q) (p + q) ν :=
    dualWeylMap ℤ ℚ (Int.castRingHom ℚ) (p + q) (p + q) ν g hg
  obtain ⟨z, hz⟩ := lp_ten_int p q ν hν c₁ c₂ hc₁ hc₂ _ _ (hLat p q ν g hg) (hLat p q ν f hf)
  refine ⟨z, ?_⟩
  have hK : lpK p q ν *
      (fockQ (hw ℚ le_rfl (fun i => ν (Fin.castAdd q i))) (hw ℚ le_rfl (fun i => ν (Fin.castAdd q i))) *
        fockQ (hw ℚ le_rfl (fun j => ν (Fin.natAdd p j))) (hw ℚ le_rfl (fun j => ν (Fin.natAdd p j)))) =
      fockQ (hw ℚ le_rfl ν) (hw ℚ le_rfl ν) := by
    have h1 := (lpHw_pos (fun i => ν (Fin.castAdd q i))).ne'
    have h2 := (lpHw_pos (fun j => ν (Fin.natAdd p j))).ne'
    rw [lpK]; field_simp
  have hs := lpT_spec p q ν ⟨intQ (p + q) (p + q) g, hgQ⟩ x
  rw [lpBeta_apply] at hs
  change fockQ (intQ (p + q) (p + q) g) (lpT p q ν x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) =
    lpK p q ν * lpTen p q (resT ℚ p q (intQ (p + q) (p + q) g)) (resT ℚ p q (x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ)) at hs
  simp only [LinearMap.coe_restrictScalars, Submodule.coe_subtype] at hfx
  rw [← hfx] at hs
  simp only [LinearMap.coe_restrictScalars, Submodule.coe_subtype, Submodule.coe_smul_of_tower]
  rw [← Int.cast_smul_eq_zsmul ℚ, Formalism.CohomologicalDescent.LR.fock_smul_left, Formalism.CohomologicalDescent.LR.fock_symm, hs, ← hK]
  calc (((c₁ * c₂ : ℕ) : ℤ) : ℚ) * (lpK p q ν * lpTen p q _ _)
      = lpK p q ν * (((c₁ * c₂ : ℕ) : ℚ) * lpTen p q (resT ℚ p q (intQ (p + q) (p + q) g))
          (resT ℚ p q (intQ (p + q) (p + q) f))) := by push_cast; ring
    _ = _ := by rw [hz]; ring
end GlobalTheory.LeviCut
