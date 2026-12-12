-- Prove2me | solution 1 for Formalism.MainNotions.TraceSpectra.chain_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:02:44.40567+00:00
-- url     : https://prove2.me/submissions/e46fb7db-fa71-4dd7-a36d-e139066bf90e

import Definitions.hex_70.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_PlDefs
import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_04.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RenameMemSupported
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Definitions.hex_cd.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemLin
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_ce.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_MemSupportedOf
import Theorems.hex_60.hex_d9.Thm_Formalism_MainNotions_TraceSpectra_le_valS_sum
import Theorems.hex_ef.hex_61.Thm_Formalism_MainNotions_TraceSpectra_mem_supported_of
import Theorems.hex_45.hex_3e.Thm_Formalism_MainNotions_TraceSpectra_of_mem_supported
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_80.hex_e1.Thm_Formalism_G0_WalkSharpP_le_top
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ba.hex_74.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_valS_mul_ge
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_66.hex_81.Thm_Formalism_MainNotions_PairMembershipBlocks_liftMon_w
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b4.hex_33.Thm_Formalism_MainNotions_TestSideWords_TwistedFiltration_G1_flt_valS_mul_ge
import Theorems.hex_2e.hex_2b.Thm_Formalism_MainNotions_TestSideWords_TwistedFiltration_G3_coeff_wCoeff
import Theorems.hex_25.hex_14.Thm_Formalism_MainNotions_TestSideWords_TwistedFiltration_G3_sum_wCoeff
import Theorems.hex_c1.hex_3f.Thm_Formalism_MainNotions_TestSideWords_TwistedFiltration_G3_valS_wCoeff_of_disj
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G3 Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J] [NeZero r]
  (Dt : SignedChainData p O r J)
namespace Formalism.MainNotions.TraceSpectra
theorem _root_.solution (hNN : ValNN) (hPM : PhMon) (hFP : FdigPh) (hFS : FdigSum) (hP : ∀ j m, 0 < Dt.P j m)
    (j : ZMod J) (i : Fin (Dt.nch j))
    (hch : ∀ x, x ∈ Dt.chainML j i ↔ (∃ m : Fin r, x = ML.wc (j - 1) m) ∨
      (∃ l : Fin (Dt.nL j), x = ML.ll j l ∧ l.val < i.val))
    (rho : (ZMod J × Fin r) × Fin r → ℕ) (b : TL J Dt.nL r × Fin r →₀ ℕ)
    (hb : ∀ (l : Fin (Dt.nL j)) (a : Fin r), Dt.sgn j l = false → b (⟨j, Sum.inl l⟩, a) = 0)
    (Pi' : MvPolynomial (ML J Dt.nL r × Fin r) (KK O))
    (hsupp : Pi' ∈ supported (KK O) {v | ∀ (j' : ZMod J) (m : Fin r) (h : 1 ≤ m.val), v.1 ≠ ML.tp j' m h})
    (T : WithTop ℤ) (hval : T ≤ valS Dt.modelLet (Dt.chainML j i) Pi') :
    T ≤ valS Dt.modelLet (Dt.chainML j i) (Dt.Fdig rho (monomial b 1 * Dt.ph Pi')) := by
  obtain ⟨w, hw⟩ : ∃ w : Set (ML J Dt.nL r), w = {x | ∃ (j' : ZMod J) (m : Fin r), x = ML.lab j' m} := ⟨_, rfl⟩
  have hdisj : Disjoint (Dt.chainML j i) w := by
    rw [Set.disjoint_left]
    intro x hx hxw
    rw [hw] at hxw
    obtain ⟨j', m', rfl⟩ := hxw
    rcases (hch _).1 hx with ⟨m, h⟩ | ⟨l, h, _⟩ <;> cases h
  have e1 : Dt.ph Pi' = ∑ M ∈ Pi'.support.image (fun μ => μ.filter (fun v => v.1 ∈ w)),
      Dt.ph (monomial M 1) * Dt.ph (wCoeff w M Pi') := by
    conv_lhs => rw [sum_wCoeff w Pi']
    rw [map_sum]
    exact Finset.sum_congr rfl fun M _ => map_mul _ _ _
  rw [e1, Finset.mul_sum, hFS]
  refine le_valS_sum _ _ _ _ _ fun M hM => ?_
  have hsM : wCoeff w M Pi' ∈ supported (KK O) {v | IsLW v.1} := by
    refine mem_supported_of _ _ fun ν hν v hv => ?_
    rw [mem_support_iff, coeff_wCoeff] at hν
    split_ifs at hν with hc
    · have hnw : v.1 ∉ w := by
        intro hvw
        have h1 : (ν.filter (fun v => v.1 ∈ w)) v = ν v := Finsupp.filter_apply_pos _ _ hvw
        rw [hc.1] at h1
        exact (Finsupp.mem_support_iff.1 hv) h1.symm
      have hMν : M + ν ∈ Pi'.support := mem_support_iff.2 hν
      have hvM : v ∈ (M + ν).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]
        have := Finsupp.mem_support_iff.1 hv
        omega
      have htp := of_mem_supported hsupp hMν hvM
      obtain ⟨x, a⟩ := v
      cases x with
      | ll j' l => trivial
      | lab j' m => exact absurd (show ML.lab j' m ∈ w by rw [hw]; exact ⟨j', m, rfl⟩) hnw
      | wc j' m => trivial
      | tp j' m h => exact absurd rfl (htp j' m h)
    · exact absurd rfl hν
  rw [hPM, ← mul_assoc, monomial_mul, one_mul, hFP p O r J Dt hP rho _ _ _ hsM]
  split_ifs with hd
  · refine le_trans ?_ (flt_valS_mul_ge _ _ _ _)
    have h0 : (0 : WithTop ℤ) ≤
        valS Dt.modelLet (Dt.chainML j i) (monomial (liftMon Dt (b + phExp Dt M)) (1 : KK O)) := by
      refine hNN (KK O) _ r Dt.modelLet _ _ fun v hv hvS => ?_
      rw [vars_monomial one_ne_zero] at hv
      obtain ⟨x, a⟩ := v
      rcases (hch x).1 hvS with ⟨m, rfl⟩ | ⟨l, rfl, _⟩
      · rfl
      · show Dt.sgn j l = true
        by_contra hs
        have hs' : Dt.sgn j l = false := by simpa using hs
        have h1 := liftMon_w Dt (b + phExp Dt M) (⟨j, Sum.inl l⟩, a)
        have h2 : Dt.liftVar (⟨j, Sum.inl l⟩, a) = (ML.ll j l, a) := rfl
        have h3 : Pof Dt (⟨j, Sum.inl l⟩, a) = 1 := rfl
        have h4 : phExp Dt M (⟨j, Sum.inl l⟩, a) = M (ML.ll j l, a) := rfl
        have h5 : M (ML.ll j l, a) = 0 := by
          obtain ⟨μ, _, rfl⟩ := Finset.mem_image.1 hM
          refine Finsupp.filter_apply_neg _ _ ?_
          rw [hw]
          rintro ⟨j', m', h⟩
          cases h
        rw [h2, h3, Nat.div_one, Finsupp.add_apply, h4, h5, hb l a hs', add_zero] at h1
        exact (Finsupp.mem_support_iff.1 hv) h1
    have h1 : T ≤ valS Dt.modelLet (Dt.chainML j i) (wCoeff w M Pi') :=
      le_trans hval (valS_wCoeff_of_disj _ _ w hdisj Pi' M)
    calc T = 0 + T := (zero_add T).symm
      _ ≤ _ := add_le_add h0 h1
  · rw [valS_zero_eq_top]; exact le_top
end Formalism.MainNotions.TraceSpectra
