-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spUniq.lt_of_hasEtaVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T12:58:41.276489+00:00
-- url     : https://prove2.me/submissions/80e1abaa-7bcf-49ce-83d2-e281aa730bf0

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_d0.hex_f0.Thm_UpperTheory_TNZ_Grp_P_spUniq_mem_etaSp
import Theorems.hex_f8.hex_af.Thm_UpperTheory_TNZ_Grp_P_spUniq_map_mem_etaSp
import Theorems.hex_35.hex_2b.Thm_UpperTheory_TNZ_Grp_P_spUniq_exists_U
import Theorems.hex_d5.hex_8d.Thm_UpperTheory_TNZ_Grp_P_spUniq_avg_intertwine
import Theorems.hex_b4.hex_8f.Thm_UpperTheory_TNZ_Grp_P_spUniq_avg_of_mem_etaSp
import Theorems.hex_45.hex_0a.Thm_UpperTheory_TNZ_Grp_P_spUniq_avg_mem_etaSp
import Theorems.hex_4a.hex_c6.Thm_UpperTheory_TNZ_Grp_P_spUniq_jm_injective
import Theorems.hex_8d.hex_b2.Thm_UpperTheory_TNZ_Grp_P_spUniq_kerSub_le
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_24.hex_4a.Thm_Formalism_MainNotions_IntegralHeckeForms_card_ne_zero
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c0.hex_06.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_mk_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_8d.hex_f6.Thm_GlobalTheory_ExportFromInputs_card_ne_zero
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_7f.hex_5b.Thm_GlobalTheory_FrameCmp_Ind_of_injective
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_96.hex_11.Thm_GlobalTheory_HermLB_isSmooth
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2b.hex_9b.Thm_GlobalTheory_SmGL_isSmooth_jacU
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_spUniq
variable {n : ℕ} (G : Grp k n)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (I : Representation ℂ (GL (Fin n) k) V)
namespace UpperTheory.TNZ.Grp.P_spUniq
theorem _root_.solution (hI : IsSmooth I) [FiniteDimensional ℂ ↥(G.etaSp (jacU G.e I))]
    {A : Type} [AddCommGroup A] [Module ℂ A] {α : Representation ℂ (GL (Fin n) k) A}
    (S : Subrepresentation I) (f : S.toRepresentation.IntertwiningMap α) (hf : Function.Surjective f)
    (hη : G.HasEtaVec (jacU G.e α)) : dd G I (kerSub I S f) < dd G I S := by
  obtain ⟨z, hz0, hz⟩ := hη
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨y, rfl⟩ := hf a
  let ι : S.toRepresentation.IntertwiningMap I := ⟨S.toSubmodule.subtype, fun _ => LinearMap.ext fun _ => rfl⟩
  have hS : IsSmooth S.toRepresentation := (IsSubquotient.of_injective ι Subtype.val_injective).isSmooth hI
  let y' : Jacquet S.toRepresentation (unipRad k G.e) := Submodule.Quotient.mk y
  obtain ⟨U, hfin, hU⟩ := exists_U G (jacU G.e S.toRepresentation) (isSmooth_jacU G.e hS) y' y'
  let _ := Fintype.ofFinite (KG G ⧸ U)
  have hwE : avg G U (jacU G.e S.toRepresentation) y' ∈ G.etaSp (jacU G.e S.toRepresentation) :=
    avg_mem_etaSp G U _ fun u hu => ⟨(hU u hu).1, (hU u hu).2.1⟩
  have hzE : (Submodule.Quotient.mk (f y) : Jacquet α (unipRad k G.e)) ∈ G.etaSp (jacU G.e α) :=
    (mem_etaSp G _ _).2 hz
  have hFw : jm G f (avg G U (jacU G.e S.toRepresentation) y') =
      (Fintype.card (KG G ⧸ U) : ℂ) • (Submodule.Quotient.mk (f y) : Jacquet α (unipRad k G.e)) := by
    rw [avg_intertwine]
    exact avg_of_mem_etaSp G U _ hzE
  have hFw0 : jm G f (avg G U (jacU G.e S.toRepresentation) y') ≠ 0 := by
    rw [hFw]
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hz0
  have hvE : jm G ι (avg G U (jacU G.e S.toRepresentation) y') ∈ G.etaSp (jacU G.e I) := map_mem_etaSp G _ hwE
  have hvS : jm G ι (avg G U (jacU G.e S.toRepresentation) y') ∈ img G I S := by
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (avg G U (jacU G.e S.toRepresentation) y')
    rw [← hu]
    exact ⟨u, u.2, rfl⟩
  have hvX : jm G ι (avg G U (jacU G.e S.toRepresentation) y') ∉ img G I (kerSub I S f) := by
    rintro ⟨x, ⟨x', hx', rfl⟩, hxv⟩
    have hw : avg G U (jacU G.e S.toRepresentation) y' = Submodule.Quotient.mk x' :=
      jm_injective G hI ι Subtype.val_injective (show _ = jm G ι (Submodule.Quotient.mk x') from hxv.symm)
    apply hFw0
    rw [hw]
    have hx'' : f x' = 0 := hx'
    show (Submodule.Quotient.mk (f x') : Jacquet α (unipRad k G.e)) = 0
    rw [hx'', Submodule.Quotient.mk_zero]
  have : FiniteDimensional ℂ ↥(img G I S ⊓ G.etaSp (jacU G.e I)) := Submodule.finiteDimensional_of_le inf_le_right
  have hle : img G I (kerSub I S f) ⊓ G.etaSp (jacU G.e I) ≤ img G I S ⊓ G.etaSp (jacU G.e I) :=
    inf_le_inf_right _ (Submodule.map_mono fun x hx => kerSub_le I S f hx)
  have hlt : img G I (kerSub I S f) ⊓ G.etaSp (jacU G.e I) < img G I S ⊓ G.etaSp (jacU G.e I) := by
    refine lt_of_le_of_ne hle fun h => hvX ?_
    have hmem : jm G ι (avg G U (jacU G.e S.toRepresentation) y') ∈ img G I S ⊓ G.etaSp (jacU G.e I) :=
      Submodule.mem_inf.2 ⟨hvS, hvE⟩
    rw [← h] at hmem
    exact (Submodule.mem_inf.1 hmem).1
  exact Submodule.finrank_lt_finrank_of_lt hlt
end UpperTheory.TNZ.Grp.P_spUniq
