-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_reproAE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:18:19.466031+00:00
-- url     : https://prove2.me/submissions/c2ae161f-18fa-4d25-b8b8-44fd1868e527

import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkbLeOneAddSq
import Definitions.hex_18.hex_ad.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkpCoefCont
import Definitions.hex_b3.hex_e4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReducedFacts
import Theorems.hex_69.hex_b6.Thm_Formalism_MainNotions_LeviCoordinates_cu_countGF
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7d.hex_7e.Thm_Formalism_MainNotions_LeviCoordinates_cu_rep_avoid
import Theorems.hex_08.hex_c6.Thm_Formalism_MainNotions_LeviCoordinates_rr_FD_of
import Theorems.hex_b7.hex_05.Thm_Formalism_MainNotions_LeviCoordinates_rr_IsReg_of
import Theorems.hex_fc.hex_79.Thm_Formalism_MainNotions_LeviCoordinates_rr_N_null
import Theorems.hex_ea.hex_e2.Thm_Formalism_MainNotions_LeviCoordinates_rr_exists_meas_rep
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_9f.hex_10.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_sigmaFinite
import Theorems.hex_49.hex_f4.Thm_Formalism_MainNotions_LeviCoordinates_rr_rep_eq
import Theorems.hex_5c.hex_1b.Thm_Formalism_MainNotions_LeviCoordinates_rr_rep_spec
import Theorems.hex_e0.hex_29.Thm_Formalism_MainNotions_LeviCoordinates_rr_secondCountable
import Theorems.hex_69.hex_7c.Thm_Formalism_MainNotions_LeviCoordinates_rrkb_step1
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hd : RegData X) (hu : UnimodA X) (hφm : Measurable X.φ) : cu.ReproAE X := by
  intro T hT hP Fv hFv
  obtain ⟨hH, hF, hR⟩ := hd
  have : SecondCountableTopology X.I.Gf := rr_secondCountable X.I X.μf
  have hL : (X.I.muA X.μf).IsMulLeftInvariant := rr_muA_left X.I X.μf
  have : (X.I.muA X.μf).IsMulRightInvariant := hu
  have : SigmaFinite (X.I.muA X.μf) := rr_muA_sigmaFinite X.I X.μf
  have hfd := rr_FD_of X.I X.μf X.fund hF
  obtain ⟨r, hrm, hr⟩ := rr_exists_meas_rep hfd
  have hTF : T Fv = Fv := by
    obtain ⟨u, rfl⟩ := hFv
    have h2 : T * T = T := hP.isIdempotentElem
    exact congrArg (fun S : X.L2 →L[ℂ] X.L2 => S u) h2
  have h1 := rrkb_step1 hfd hφm hrm hr (rr_IsReg_of X.I X.μf X.fund X.R hR) T hT.1 hT.2 Fv
  rw [hTF] at h1
  have hZ : X.μ {x | ¬ (Fv : X.I.GA → ℂ) x = ∫ g, X.φ g * (Fv : X.I.GA → ℂ) (r (x * g)) ∂(X.I.muA X.μf)} = 0 :=
    ae_iff.1 h1
  have hN : cu_mu X (rr_N (rr_GF X.I) X.fund) = 0 := rr_N_null hfd
  filter_upwards [cu_rep_avoid X hL (cu_countGF X) hF _ hZ] with z hz
  have hz' : (Fv : X.I.GA → ℂ) (X.I.rep X.fund z) =
      ∫ g, X.φ g * (Fv : X.I.GA → ℂ) (r (X.I.rep X.fund z * g)) ∂(X.I.muA X.μf) := by
    by_contra hcon
    exact hz hcon
  show (Fv : X.I.GA → ℂ) (X.I.rep X.fund z) = _
  rw [hz']
  obtain ⟨γ, g1, g2, -⟩ := rr_rep_spec hfd z
  have hNz : cu_mu X ((fun g => z * g) ⁻¹' rr_N (rr_GF X.I) X.fund) = 0 := by
    rw [measure_preimage_mul]; exact hN
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 hNz] with g hg
  have hg' : z * g ∉ rr_N (rr_GF X.I) X.fund := hg
  have e1 : X.I.rep X.fund z = γ * z := g2
  obtain ⟨γ', k1, k2, k3⟩ := hr (X.I.rep X.fund z * g)
  have e2 : r (X.I.rep X.fund z * g) = rr_rep X.I.GFset X.fund (z * g) := by
    rw [k2, e1]
    have k3' : (γ' * γ) * (z * g) ∈ X.fund := by
      rw [e1] at k3
      simpa [mul_assoc] using k3
    rw [show rr_rep X.I.GFset X.fund (z * g) = (γ' * γ) * (z * g) from
      rr_rep_eq hfd hg' ((rr_GF X.I).mul_mem k1 g1) k3']
    simp only [mul_assoc]
  rw [e2, mul_comm]
  rfl
end Formalism.MainNotions.LeviCoordinates
