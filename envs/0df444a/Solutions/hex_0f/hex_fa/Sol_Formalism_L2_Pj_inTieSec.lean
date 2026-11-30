-- Prove2me | solution 1 for Formalism.L2.Pj.inTieSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:47:44.118132+00:00
-- url     : https://prove2.me/submissions/0dfcf888-c511-4abc-a2d7-b2ec0fe7e46d

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_9b.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormalizedValuationMul
import Theorems.hex_d7.hex_0d.Thm_Formalism_L2_Pj_nval_frac
import Theorems.hex_37.hex_1c.Thm_Formalism_L2_Pj_e_mul_nval
import Theorems.hex_8f.hex_02.Thm_Formalism_L2_Pj_normalized_valuation_mul
import Theorems.hex_97.hex_68.Thm_Formalism_L2_Pj_toE_add_coe
import Theorems.hex_00.hex_08.Thm_Formalism_L2_Pj_SecPt_lift_alg
import Theorems.hex_16.hex_a0.Thm_Formalism_L2_Pj_SecPt_lift_frac
import Theorems.hex_7e.hex_05.Thm_Formalism_L2_Pj_SecPt_lift_JHK
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_24.Thm_Formalism_L2_Pj_nval_mul
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_7a.hex_b2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_toHK
import Theorems.hex_e0.hex_c2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_toHK0
import Theorems.hex_59.hex_ed.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_weightZeroFraction
import Theorems.hex_d4.hex_81.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coord_smul_self
import Theorems.hex_94.hex_c2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ep_pos
import Theorems.hex_96.hex_6b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_restriction_apply_eq_reduction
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
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
namespace Formalism.L2.Pj
theorem _root_.solution : InTieSecSt := by
  intro D B P j X E hM ka wL wF G la S y hs g0 hdep het hg0 hgen ζ
  have hd := hdep ζ
  have hg0' := hg0 ζ
  have het' : j < D.R.m → (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc _ G.et)) ≠ 0 := fun hj => het hj ζ
  set h := hs ζ with hh
  have hb : h.ev (sec (xplus X E hM) la G.w 0) ≠ 0 := h.s0.ne_zero
  have he := h.ep_pos
  have hvat : ∀ (w : WeightFamilies.Wt D j) (F : B.Cusp j w), (xplus X E hM).vAt la (.inr (y ζ)) ((xplus X E hM).inc w F) =
      nval h.T.V (ep (unifO (xplus X E hM) la G.N) ζ) (h.ev (emb (xplus X E hM) la G.N (X.inc w F))) :=
    fun w F => h.hv w F
  have hQy : (secQ y hs g0).y ζ = .inr (y ζ) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQy, hd, nval_of_ne hb]; exact EReal.coe_ne_top _
  · rw [hQy, hd, nval_of_ne hb]; exact EReal.coe_ne_bot _
  · intro hj
    rw [hQy, hvat, nval_of_ne (het' hj)]; exact EReal.coe_ne_top _
  · refine ⟨vV h.T.V (h.ev (sec (xplus X E hM) la G.w 0)), ?_⟩
    simp only [LocalPointData.nu, hQy, hd]
    exact normalized_valuation_mul he _ (hs ζ).s0.ne_zero
  · change (((vV h.T.V (h.ev (emb (xplus X E hM) la G.N (X.inc wF g0))) : ℤ) : ℝ) : EReal) =
      (ep (unifO (xplus X E hM) la G.N) ζ : EReal) * (xplus X E hM).vAt la (.inr (y ζ)) ((xplus X E hM).inc wF g0)
    rw [hvat, e_mul_nval he, nval_of_ne hg0']
    simp
  · intro k g
    rw [h.ord, coe_weightZeroFraction, h.lift_frac, nval_frac he _ _ hb, hQy, hvat, hd]
    rfl
  · intro k g
    have hgen' : IsGen (OsK (xplus X E hM) la G.w) ((secQ y hs g0).e) := hgen
    set a := toA0K (xplus X E hM) la G.w wF (toHK (xplus X E hM) la G.w wF k
      ⟨emb (xplus X E hM) la G.N ((xplus X E hM).inc _ g), emb_mem_Vw (xplus X E hM) la G.N _ g⟩) with ha
    obtain ⟨x, hx⟩ := toOsK_surjective (xplus X E hM) la G.w (coord ((secQ y hs g0).e) a)
    have hca : coord ((secQ y hs g0).e) a • (secQ y hs g0).e = a := coord_smul_self hgen' a
    have h1 : toA0K (xplus X E hM) la G.w wF (x • toHK0 (xplus X E hM) la G.w wF
        ⟨emb (xplus X E hM) la G.N (X.inc wF g0), emb_mem_Vw (xplus X E hM) la G.N wF g0⟩) = a := by
      rw [map_smul, ← restriction_apply_eq_reduction, ← hca, ← hx]
      exact (algebraMap_smul (OsK (xplus X E hM) la G.w) x _).symm
    have h2 := (Submodule.Quotient.eq _).1 h1
    have h3 := h.lift_JHK h2
    rw [Submodule.coe_sub, map_sub, sub_eq_zero, Submodule.coe_smul, Algebra.smul_def, map_mul, coe_toHK0,
      coe_toHK, h.lift_alg] at h3
    have h3' : h.lift (x : Lw (xplus X E hM) la G.w) * h.ev (emb (xplus X E hM) la G.N (X.inc wF g0)) =
        h.lift (frac (xplus X E hM) la G.w k (emb (xplus X E hM) la G.N ((xplus X E hM).inc _ g))) := h3
    have hord := h.ord x
    rw [hx] at hord
    simp only [LocalPointData.ordA, ordV]
    rw [toE_add_coe, hord]
    change nval h.T.V 1 (h.lift (x : Lw (xplus X E hM) la G.w)) +
      (((vV h.T.V (h.ev (emb (xplus X E hM) la G.N (X.inc wF g0))) : ℤ) : ℝ) : EReal) = _
    have hm := nval_mul (V := h.T.V) 1 (h.lift (x : Lw (xplus X E hM) la G.w))
      (h.ev (emb (xplus X E hM) la G.N (X.inc wF g0)))
    rw [h3', nval_of_ne hg0'] at hm
    have hc : (((vV h.T.V (h.ev (emb (xplus X E hM) la G.N (X.inc wF g0))) : ℤ) : ℝ) : EReal) =
        (((vV h.T.V (h.ev (emb (xplus X E hM) la G.N (X.inc wF g0))) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : EReal) := by simp
    rw [hc, ← hm, h.lift_frac, nval_frac he _ _ hb, hQy, hvat, hd]
    rfl
end Formalism.L2.Pj
