-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.oo_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:39:48.611039+00:00
-- url     : https://prove2.me/submissions/2375190c-a64b-4543-8a9a-b11f27b59efd

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Theorems.hex_f9.hex_41.Thm_Formalism_L2_SG_TermOp_Vanish_setIntegral_fd_eq
import Theorems.hex_d9.hex_f8.Thm_Formalism_L2_SG_TermOp_Vanish_setIntegral_image_mul
import Theorems.hex_8b.hex_8a.Thm_Formalism_L2_SG_TermOp_Vanish_isSF_image_mul
import Theorems.hex_3c.hex_20.Thm_Formalism_L2_SG_TermOp_Vanish_ROsub_countable
import Theorems.hex_1a.hex_3b.Thm_Formalism_L2_SG_TermOp_Vanish_psiInfU_norm
import Theorems.hex_08.hex_1a.Thm_Formalism_L2_SG_TermOp_Vanish_wu_N
import Theorems.hex_93.hex_e0.Thm_Formalism_L2_SG_TermOp_Vanish_integrand_inv
import Theorems.hex_95.hex_31.Thm_Formalism_L2_SG_TermOp_Vanish_roset_conj
import Theorems.hex_2f.hex_3e.Thm_Formalism_L2_SG_TermOp_Vanish_rankOneInnerOperator_smul_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution (hN : NLamNinf) (hC : ChiTrivialC) {D : D7} {X : HidaSetting D} (Y : Full X) {u u' : D.what₂.Word}
    {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} (hΛ : Λ ∈ Y.what₂ u) (hΛ' : Λ' ∈ Y.what₂ u')
    (p : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ') {n n' : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hn : n ∈ NLam Λ (lf D (X.Fu u))) (hn' : n' ∈ NLam Λ' (lf D (X.Fu u'))) {xn xn' : X.B.I.GA}
    (hxn : RatLink X xn n) (hxn' : RatLink X xn' n') {Ωp Ωq : Set X.B.I.Ginf}
    (hΩp : IsSFund X.B.I (ROset X (X.Fu u) (X.Fu u') Λ Λ' p.1.2) Ωp)
    (hΩq : IsSFund X.B.I (ROset X (X.Fu u) (X.Fu u') Λ Λ' (n * p.1.2 * n')) Ωq) :
    (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
     OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ωq (X.Wu u) (X.Wu u') (xn * p.1.1 * xn').1) =
      (X.psiInfU u xn.1 * X.psiInfU u' xn'.1) •
        (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
         OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ωp (X.Wu u) (X.Wu u') p.1.1.1) := by
  haveI := FiniteDimensional.complete ℂ (X.Vpi u)
  haveI := ROsub_countable X (X.Fu u) (X.Fu u') Λ Λ' p.1.2
  have hxN : xn.1 ∈ X.NinfU u := hN D X u Λ xn n hxn hn
  have hxN' : xn'.1 ∈ X.NinfU u' := hN D X u' Λ' xn' n' hxn' hn'
  have hpsi : starRingEnd ℂ (X.psiInfU u' xn'.1) * X.psiInfU u' xn'.1 = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, psiInfU_norm]
    simp
  have hW' : ∀ z, X.Wu u' (xn'.1⁻¹ * z) = starRingEnd ℂ (X.psiInfU u' xn'.1) • X.Wu u' z := by
    intro z
    have h := wu_N X u' hxN' (xn'.1⁻¹ * z)
    rw [mul_inv_cancel_left] at h
    rw [h, smul_smul, hpsi, one_smul]
  have hS : ∀ s, s ∈ ROset X (X.Fu u) (X.Fu u') Λ Λ' p.1.2 ↔
      xn.1⁻¹⁻¹ * s * xn.1⁻¹ ∈ ROset X (X.Fu u) (X.Fu u') Λ Λ' (n * p.1.2 * n') := by
    intro s
    rw [inv_inv]
    exact roset_conj X hn hn' hxn s
  have hΩ'' : IsSF (ROset X (X.Fu u) (X.Fu u') Λ Λ' p.1.2) ((fun x => xn.1⁻¹ * x) '' Ωq) :=
    isSF_image_mul xn.1⁻¹ hS hΩq
  have himg : (fun x => xn.1 * x) '' ((fun x => xn.1⁻¹ * x) '' Ωq) = Ωq := by
    rw [Set.image_image]
    simp
  have e : ∀ y, (xn * p.1.1 * xn').1⁻¹ * (xn.1 * y) = xn'.1⁻¹ * (p.1.1.1⁻¹ * y) := fun y => by
    show (xn.1 * p.1.1.1 * xn'.1)⁻¹ * (xn.1 * y) = _
    group
  simp only [OO]
  rw [← himg, setIntegral_image_mul _ xn.1]
  simp only [e, wu_N X u hxN, hW', rankOneInnerOperator_smul_smul, starRingEnd_self_apply, integral_smul]
  congr 1
  exact setIntegral_fd_eq (ROsub X (X.Fu u) (X.Fu u') Λ Λ' p.1.2) _ hΩ'' hΩp _
    (fun s hs x => integrand_inv hN hC Y hΛ hΛ' p s hs x)
end Formalism.L2.SG.TermOp.Vanish
