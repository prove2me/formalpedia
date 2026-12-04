-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.chiTrivialC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:15.169303+00:00
-- url     : https://prove2.me/submissions/a09ba76d-4401-4a2f-9392-9ca231e38b9f

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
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
import Theorems.hex_ab.hex_26.Thm_Formalism_L2_SG_TermOp_ratLink_mem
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
theorem _root_.solution (hN : NLamNinf) (hNf : NLamNfin) (hK : NilradicalConjLevel) (hCol : ColPass)
    (hP : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), Formalism.L2.SG.PoincareInHH.Cut.PsiProd X u) :
    ChiTrivialC := by
  intro D X Y u u' Λ Λ' hΛ hΛ' p s hs
  obtain ⟨x, n, hx, rfl, hn, hn'⟩ := hs
  have hp : RatLink X p.1.1 p.1.2 := p.2.1
  have hyl : RatLink X (p.1.1⁻¹ * x * p.1.1) (p.1.2⁻¹ * n * p.1.2) :=
    ratLink_mul X (ratLink_mul X (ratLink_inv X hp) hx) hp
  have hxN : x.1 ∈ X.NinfU u := hN D X u Λ x n hx hn
  have hxF : x.2 ∈ X.NfinU u := hNf D X u Λ x n hx hn
  have hyN : (p.1.1⁻¹ * x * p.1.1).1 ∈ X.NinfU u' := hN D X u' Λ' _ _ hyl hn'
  have hyF : (p.1.1⁻¹ * x * p.1.1).2 ∈ X.NfinU u' := hNf D X u' Λ' _ _ hyl hn'
  have hPx := hP D X u x (ratLink_mem X hx) hxN hxF
  have hPy := hP D X u' _ (ratLink_mem X hyl) hyN hyF
  obtain ⟨ρ, ρ', hρ, hρ', hk⟩ := hCol D X Y u u' Λ Λ' hΛ hΛ' p
  rw [← hρ] at hn
  obtain ⟨-, -, hkx⟩ := hK D X Y u ρ x n hn hx
  obtain ⟨-, -, hky⟩ := hK D X Y u' ρ' _ _ (by rw [hρ']; exact hn') hyl
  have hpsiE : ∀ a, X.psiEf a ≠ 0 := by
    intro a h
    have h1 : X.psiEf (a + -a) = X.psiEf a * X.psiEf (-a) := X.psiEf_add _ _
    rw [add_neg_cancel, X.psiEf_int 0 (zero_mem _), h, zero_mul] at h1
    exact one_ne_zero h1
  have hcomm : (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)⁻¹ * x.2 * (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u) *
      kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) p.1.1 =
      kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) p.1.1 *
        ((((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')⁻¹ * (p.1.1⁻¹ * x * p.1.1).2 *
          (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')) := by
    simp only [kOf, Prod.snd_mul, Prod.snd_inv]
    group
  have hF1 := (hkx _ hk).1
  have hF2 := (hky _ hk).2
  rw [hcomm] at hF1
  have hne : chiN X (kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) p.1.1) ≠ 0 := hpsiE _
  have hψf : X.psiFinU u x.2 = X.psiFinU u' (p.1.1⁻¹ * x * p.1.1).2 := by
    have h3 := hF1.symm.trans hF2
    rw [mul_comm (chiN X _)] at h3
    exact mul_right_cancel₀ hne h3
  have e : (p.1.1⁻¹ * x * p.1.1).1 = p.1.1.1⁻¹ * x.1 * p.1.1.1 := rfl
  rw [← e]
  have hF0 : X.psiFinU u x.2 ≠ 0 := fun h => by
    rw [h, mul_zero] at hPx
    exact zero_ne_one hPx
  rw [hψf] at hPx hF0
  exact mul_right_cancel₀ hF0 (hPx.trans hPy.symm)
end Formalism.L2.SG.TermOp.Vanish
