-- Prove2me | solution 1 for PI.SupportDatumW.determinant_form_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:56.136858+00:00
-- url     : https://prove2.me/submissions/367818e4-0282-40df-9efc-9f21727dbbe3

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_36.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Blocks
import Definitions.hex_30.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_PowModTwoOfSq
import Definitions.hex_8b.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ModKUnitMul
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Theorems.hex_9e.hex_16.Thm_PI_SupportDatumW_blkDet_append
import Theorems.hex_a2.hex_ce.Thm_PI_SupportDatumW_blkDet_map
import Theorems.hex_a2.hex_7e.Thm_PI_SupportDatumW_modPt_det
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_95.hex_c7.Thm_PI_SupportDatumW_Hm_add
import Theorems.hex_0b.hex_41.Thm_PI_SupportDatumW_blkDet_ne_zero
import Theorems.hex_82.hex_29.Thm_PI_SupportDatumW_dmin_last_big
import Theorems.hex_8b.hex_88.Thm_PI_SupportDatumW_dmin_last_one
import Theorems.hex_2f.hex_68.Thm_PI_SupportDatumW_dmin_top
import Theorems.hex_f5.hex_b0.Thm_PI_SupportDatumW_hF_pow
import Theorems.hex_fc.hex_8a.Thm_PI_SupportDatumW_prodFac_append
import Theorems.hex_e6.hex_cc.Thm_PI_SupportDatumW_prodFac_noTop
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
open PI PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.SupportDatumW
theorem _root_.solution : DetForm := by
  intro D δ p T T'
  refine ⟨cKind D δ T T' p, fun w a ha => ?_⟩
  have hne : ∀ b ∈ w.1, b.1 ≠ 0 := fun b hb => (w.2.1 b hb).1
  rw [modPt_det D δ T T' p w a ha, blkDet_map D δ T T' p w.1 1 hne, dmin_top]
  congr 1
  obtain ⟨head, ⟨t, s⟩, hw⟩ : ∃ head b, w.1 = head ++ [b] := by
    have hnil : w.1 ≠ [] := by
      intro h0
      have h1 := w.2.2
      rw [h0, List.map_nil, List.sum_nil] at h1
      omega
    exact ⟨w.1.dropLast, w.1.getLast hnil, (List.dropLast_append_getLast hnil).symm⟩
  have hsum := w.2.2
  rw [hw] at hsum
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at hsum
  have hts := w.2.1 (t, s) (by rw [hw]; simp)
  have hhead : ∀ b ∈ head, 1 ≤ b.2 := fun b hb => (w.2.1 b (by rw [hw]; simp [hb])).2
  have hs1 : 1 ≤ s := hts.2
  rw [hw, prodFac_append, prodFac_noTop D δ T T' p head 1 le_rfl hhead (by omega)]
  simp only [prodFac, mul_one]
  rcases Nat.lt_or_ge s 2 with hs | hs
  · have hs' : s = 1 := by omega
    subst hs'
    have hk : Dmin w D.R.rS = blkDet head := dmin_last_one D w head t hw
    have hkne : blkDet head ≠ 0 :=
      blkDet_ne_zero head (fun b hb => hne b (by rw [hw]; simp [hb]))
    have hz : zetaOf w = t := by
      unfold zetaOf
      rw [hk, dmin_top, hw, blkDet_append]
      have h1 : blkDet [(t, 1)] = t := by simp [blkDet]
      rw [h1, mul_div_cancel_left₀ t hkne]
    have hkind : kind w = some t := by
      unfold kind
      rw [if_neg (by rw [hk]; exact hkne), hz]
    rw [hkind]
    simp only [cKind, pow_one]
    have h2 : (head.map Prod.snd).sum = D.R.rS := by omega
    rw [h2, Nat.add_comm 1 D.R.rS]
  · have hk : Dmin w D.R.rS = 0 := dmin_last_big D w head t s hw hs
    have hkind : kind w = none := by
      unfold kind
      rw [if_pos hk]
    rw [hkind]
    simp only [cKind]
    have hg : gF D δ T T' p (1 + (head.map Prod.snd).sum) s t =
        hF D δ p (1 + (head.map Prod.snd).sum) s := by
      unfold gF
      rw [if_neg (by omega)]
    rw [hg, hF_pow D δ p _ s (by omega) (by omega), ← Hm_add]
    congr 1
end PI.SupportDatumW
