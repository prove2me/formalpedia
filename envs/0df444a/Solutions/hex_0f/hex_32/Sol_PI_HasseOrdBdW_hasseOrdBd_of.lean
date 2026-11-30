-- Prove2me | solution 1 for PI.HasseOrdBdW.hasseOrdBd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:26:31.642415+00:00
-- url     : https://prove2.me/submissions/cd94bd8f-8ab1-4c7d-95c0-802b4993ab45

import Definitions.hex_f2.hex_85.Def_Formalism_PeriodIntegrals_HasseOrdBd
import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Theorems.hex_9a.hex_9e.Thm_PI_HasseOrdBdW_toE_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7a.hex_b2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_toHK
import Theorems.hex_bf.hex_0c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_bcV_mul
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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.HasseOrdBdW
namespace PI.HasseOrdBdW
theorem _root_.solution (h1 : S1) (h2 : S2) (h3 : S3) (h4 : S4) : PI.HasseOrdBd := by
  intro D B P j X ka wL wF G la Q S T hPIC hC hTie hW f β hβ hx ζ
  obtain ⟨hdT, hdB, -, -, -, -, hT⟩ := hTie ζ
  obtain ⟨h30, h3m⟩ := h3 G la Q hPIC hC ζ
  set d := (X.depth S.sW wL la (Q.y ζ)).toReal with hd_def
  have hd : X.depth S.sW wL la (Q.y ζ) = (d : EReal) := (EReal.coe_toReal hdT hdB).symm
  obtain ⟨m, hmn, hform⟩ := h1 X la G.w T β
  have e1 : (frac X la G.w T (emb X la G.N (X.inc _ f)) : Lc X la G.w) =
      algebraMap (Rp X la G.N) (Lc X la G.w) (bcV X la G.N (X.bc la (X.inc _ f))) * wi X la G.w ^ T := rfl
  have key : hasse X la G.w β (frac X la G.w T (emb X la G.N (X.inc _ f))) =
      (m : Lc X la G.w) * (algebraMap (Rp X la G.N) (Lc X la G.w)
        (emb X la G.N (X.inc _ f) * ∏ k, emb X la G.N (X.inc wL (G.w k)) ^ β (0, k)) *
          wi X la G.w ^ (T + β.sum fun _ n => n)) := by
    rw [e1, hasse_bcV_mul, hform, map_mul, emb_eq_bcV]
    ring
  have main : ∀ z : ↥(HK X la G.w wF),
      (z : Lw X la G.w) = hasse X la G.w β (frac X la G.w T (emb X la G.N (X.inc _ f))) →
      (ep (unifO X la G.N) ζ : EReal) *
          (X.vAt la (Q.y ζ) (X.inc _ f) - (T : EReal) * X.depth S.sW wL la (Q.y ζ)) ≤
        toE (Q.ordA ζ (toA0K X la G.w wF z)) := by
    intro z hz
    by_cases hm : m = 0
    · have hz0 : z = 0 := by
        apply Subtype.ext
        have := hz.trans key
        rw [hm] at this
        simp only [Int.cast_zero, zero_mul] at this
        exact this
      rw [hz0, map_zero, h30]
      simp [toE]
    · have hn := hmn hm
      obtain ⟨g', hg', hv⟩ := h2 X la (Q.y ζ) G.w d
        (fun k => by rw [← hd]; exact iInf₂_le (G.w k) (hW k)) T f (fun k => β (0, k)) _ hn
      have hz' : z = m • toHK X la G.w wF (T + β.sum fun _ n => n)
          ⟨emb X la G.N (X.inc _ g'), emb_mem_Vw X la G.N _ g'⟩ := by
        apply Subtype.ext
        have h5 : ((m • toHK X la G.w wF (T + β.sum fun _ n => n)
            ⟨emb X la G.N (X.inc _ g'), emb_mem_Vw X la G.N _ g'⟩ : ↥(HK X la G.w wF)) : Lw X la G.w) =
            m • frac X la G.w (T + β.sum fun _ n => n) (emb X la G.N (X.inc _ g')) := by
          rw [AddSubgroupClass.coe_zsmul, coe_toHK]
        have h6 : algebraMap (Rp X la G.N) (Lc X la G.w)
            (emb X la G.N (X.inc _ f) * ∏ k, emb X la G.N (X.inc wL (G.w k)) ^ β (0, k)) =
            algebraMap (Rp X la G.N) (Lc X la G.w) (emb X la G.N (X.inc _ g')) := by
          rw [← hg']
          congr 1
          simp only [map_mul, map_prod, map_pow]
        have h7 : ((m : Lc X la G.w) * (algebraMap (Rp X la G.N) (Lc X la G.w) (emb X la G.N (X.inc _ g')) *
            wi X la G.w ^ (T + β.sum fun _ n => n)) : Lc X la G.w) =
            (m • frac X la G.w (T + β.sum fun _ n => n) (emb X la G.N (X.inc _ g')) : Lw X la G.w) := by
          rw [zsmul_eq_mul]
          rfl
        rw [h5]
        exact hz.trans (key.trans ((congrArg (fun t => (m : Lc X la G.w) * (t * wi X la G.w ^ (T + β.sum fun _ n => n))) h6).trans h7))
      have htie := hT (T + β.sum fun _ n => n) g'
      rw [hd] at htie ⊢
      rw [hz', map_zsmul]
      calc (ep (unifO X la G.N) ζ : EReal) * (X.vAt la (Q.y ζ) (X.inc _ f) - (T : EReal) * (d : EReal))
          ≤ (ep (unifO X la G.N) ζ : EReal) * (X.vAt la (Q.y ζ) (X.inc _ g') -
              ((T + β.sum fun _ n => n : ℕ) : EReal) * (d : EReal)) :=
            h4 _ _ _ d T _ (X.vAt_ne_bot la _ _) hv
        _ = toE (Q.ordA ζ (toA0K X la G.w wF (toHK X la G.w wF (T + β.sum fun _ n => n)
              ⟨emb X la G.N (X.inc _ g'), emb_mem_Vw X la G.N _ g'⟩))) := htie.symm
        _ ≤ _ := toE_mono (h3m m _)
  exact main _ rfl
end PI.HasseOrdBdW
