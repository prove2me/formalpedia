-- Prove2me | solution 1 for CompanionTheory.RgGu.SRC.segTwo_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T02:00:08.730474+00:00
-- url     : https://prove2.me/submissions/d1301278-23b9-418c-9b5b-387584d8d867

import Definitions.hex_e4.hex_fb.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_IsSubquotientJacMultiProdOfSub
import Definitions.hex_02.hex_72.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_IsSubquotientJacOfLe
import Definitions.hex_a1.hex_23.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_HasFiniteLengthJacSub
import Definitions.hex_ce.hex_0e.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_ExistsUniqueIrredSub
import Definitions.hex_04.hex_a9.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SrEasy
import Definitions.hex_18.hex_97.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SrMult
import Definitions.hex_2f.hex_44.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SrPerm
import Definitions.hex_85.hex_87.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_JhMultRevJacSub
import Definitions.hex_fc.hex_8f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegRepOf
import Theorems.hex_66.hex_b3.Thm_CompanionTheory_Pf1_SegRepC_SegTwo_hasFiniteLength_jac_sub
import Theorems.hex_22.hex_08.Thm_CompanionTheory_Pf1_SegRepC_SegTwo_isIrreducible_segTensor
import Theorems.hex_25.hex_7a.Thm_CompanionTheory_Pf1_SegRepC_Uniq_exists_unique_irred_sub
import Theorems.hex_da.hex_9c.Thm_CompanionTheory_RgGu_SRC_constituents_jac_sub
import Theorems.hex_ad.hex_27.Thm_CompanionTheory_RgGu_SRC_hasFiniteLength_jac_sub
import Theorems.hex_75.hex_71.Thm_CompanionTheory_RgGu_SRC_isIrreducible_segTensor
import Theorems.hex_51.hex_76.Thm_CompanionTheory_RgGu_SRC_jhMult_jac_multiProd
import Theorems.hex_ee.hex_ef.Thm_CompanionTheory_RgGu_SRC_jhMult_rev_jac_sub
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5a.hex_7d.Thm_GlobalTheory_CompanionTheory_FineStep_nonempty_equiv_of_jhMult_eq_one
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_05.hex_b2.Thm_GlobalTheory_Whittaker_IsGeneric_of_surjective
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_1b.hex_1f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_jhMult_jac_multiProd_0783eae9c113
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel
open CompanionTheory.Pf1.SegRepC CompanionTheory.Pf1.SegRepC.SegTwo
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.SRC
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace CompanionTheory.RgGu.SRC
theorem _root_.solution (hG : GeometricLemma) (hR : RhoNuRhoReducible) : CompanionTheory.Pf1.SegRepC.SegTwo := by
  intro k _ _ _ _ d hd σ hσ
  have h2 : (0 : ℕ) < 2 := by decide
  obtain ⟨S, hS, hU, h1⟩ := Uniq.exists_unique_irred_sub hd h2 σ hσ (SRC.jhMult_jac_multiProd hG hd h2 σ hσ)
  refine ⟨S, hS, hU, ?_⟩
  refine GlobalTheory.CompanionTheory.FineStep.nonempty_equiv_of_jhMult_eq_one _ _ (SRC.isIrreducible_segTensor hd σ) (SRC.hasFiniteLength_jac_sub hd σ hσ S) h1 fun X _ _ ρ hρ hs => ?_
  rcases SRC.constituents_jac_sub hG hd σ hσ S ρ hρ hs with h | h'
  · exact h
  · obtain ⟨φ⟩ := h'
    exfalso
    refine jhMult_ne_zero_iff.2 ?_ (SRC.jhMult_rev_jac_sub hG hR hd σ hσ S hS h1)
    exact (IsSubquotient.of_surjective φ.toIntertwiningMap fun w => ⟨φ.symm w, φ.apply_symm_apply w⟩).trans hs
end CompanionTheory.RgGu.SRC
