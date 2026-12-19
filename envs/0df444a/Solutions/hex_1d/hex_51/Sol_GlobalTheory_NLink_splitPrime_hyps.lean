-- Prove2me | solution 1 for GlobalTheory.NLink.splitPrime_hyps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:23:50.543998+00:00
-- url     : https://prove2.me/submissions/ecd4bb02-c7ea-405d-bbeb-01649310a239

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_54.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitBoundOfParamsStatement
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetPointGoodStatement
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmG2TwistSetupStatement
import Definitions.hex_08.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmG5SetupStatement
import Definitions.hex_8b.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftColumnRowSetupStatement
import Definitions.hex_2e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmH0SetupStatement
import Definitions.hex_4e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientSubContinuitySetupStatement
import Definitions.hex_34.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBlochKatoConditionOfWachModulesStatement
import Definitions.hex_43.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeWachModuleExistsProofStatement
import Definitions.hex_7f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremTbOfLocalBlochKatoDualityEulerStatement
import Definitions.hex_e5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoAnnihilatorAllOfTateDualityEulerCharStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateFinitenessAllOfLocalTateDualityStatement
import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StatementJAll
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysOnCondOfEveryDatum
import Definitions.hex_0f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolySpanAndHomRelationsOfAdmissible
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_a9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedPlacesDeclared
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_db.hex_f5.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_dual
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_05.hex_e9.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_sub
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_31.hex_06.Thm_GlobalTheory_DRFil_Adapted_dual
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_Decompl_Near_sub
import Theorems.hex_c3.hex_94.Thm_GlobalTheory_ExpDef_Small_sub
import Theorems.hex_d4.hex_c8.Thm_GlobalTheory_ExpImage_Lifts_sub
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_f2.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaloisLatticeModuleActions_GeneratorBound_le
import Theorems.hex_6a.hex_63.Thm_GlobalTheory_JumpShapeAt_shape
import Theorems.hex_bb.hex_26.Thm_GlobalTheory_JumpStatement_holds_all
import Theorems.hex_00.hex_3a.Thm_GlobalTheory_NFacts_Core_admA
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_4d.hex_ad.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_Cj_sub
import Theorems.hex_fe.hex_26.Thm_GlobalTheory_Published_cheb_holds
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_74.hex_aa.Thm_GlobalTheory_T_admG2_twist_setup
import Theorems.hex_cd.hex_2d.Thm_GlobalTheory_T_admG5_setup
import Theorems.hex_3e.hex_7d.Thm_GlobalTheory_T_admH0_setup
import Theorems.hex_41.hex_99.Thm_GlobalTheory_T_ambient_sub_continuity_setup
import Theorems.hex_fd.hex_ae.Thm_GlobalTheory_T_blochKatoAnnihilator_all_of_tateDuality_eulerChar
import Theorems.hex_7f.hex_3a.Thm_GlobalTheory_T_crystallineLatticeWachModuleExists_proof
import Theorems.hex_58.hex_dc.Thm_GlobalTheory_T_lift_column_row_setup
import Theorems.hex_df.hex_68.Thm_GlobalTheory_T_localBlochKatoCondition_of_wachModules
import Theorems.hex_1f.hex_24.Thm_GlobalTheory_T_set_point_good
import Theorems.hex_e5.hex_a7.Thm_GlobalTheory_T_split_bound_of_params
import Theorems.hex_f2.hex_e5.Thm_GlobalTheory_T_tateFinitenessAll_of_localTateDuality
import Theorems.hex_44.hex_ce.Thm_GlobalTheory_T_theorem_tb_of_local_blochKato_duality_euler
import Theorems.hex_a8.hex_26.Thm_GlobalTheory_charpoly_span_and_hom_relations_of_admissible
import Theorems.hex_3d.hex_25.Thm_GlobalTheory_crysOnCond_all
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory GlobalTheory.NLink
namespace GlobalTheory.NLink
theorem _root_.solution : Hypotheses₂ → ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (nch : NChoice D) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (X : KillingConditions.HubData D) (C₂ : ℝ), Setup L nch HW X C₂ → ∀ i, TwistedPlaces.TwLoc D i → D.nd.l i ∉ TwistedPlaces.gset D → KillingConditions.RangeAD L X.exc (D.nd.l i) → TwistedPlaces.SplitK D (D.nd.l i) → ∃ ep, EmbeddingTypes.hypDecl i (X.dc i) ep ∧ (∀ v ∈ placesOver D.host.E (D.nd.l i), v.asIdeal.ramificationIdx ℤ = 1) ∧ ∀ π ∈ D.nd.Zgood i, EmbeddingTypes.admitted i (X.r i) (X.ρ i) π (X.dc i) ep (X.eS i) (X.c0 i) (X.cB i) := by
  intro Pr D L P nch HW F Cm X C₂ S i hTw hg hR hSp
  have fa := S.facts
  have hJ : AdmissibleParameterJ.ConclusionJa D := (GlobalTheory.JumpStatement.holds_all D L (fa.admJ L S.par)).1
  have hb : ((0 : ℕ) : ℝ) ≤ L.sc.b := by
    rw [Nat.cast_zero]; exact (Real.exp_pos _).le
  have hL : (1 : ℝ) ≤ L.sc.L := by have := S.big; linarith
  have hub := GlobalTheory.T.split_bound_of_params Pr.font Pr.fin GlobalTheory.Published.cheb_holds D L HW F (rowC C₂) nch X 120 0 S.canon P hL le_rfl hb
    (fa.admJ L S.par) S.par67 fa.toCore.admA fa.Conclusion1.1 fa.Conclusion1.2.2 fa.Conclusion2.1 fa.Conclusion2.2.2 fa.rhoBar fa.large.2.1
    fa.large.2.2 fa.nct fa.trip fa.same fa.block fa.muUnr fa.depthG
  obtain ⟨_, _, _, _, _, _, _, hRest, hTB, hRow, _⟩ := hub
  obtain ⟨hDecl, hRam, hType, hPt, _⟩ := hRow i hTw hg hR hSp
  refine ⟨hJ.choose, hDecl hJ, hRam, ?_⟩
  intro π hπ
  have sp := GlobalTheory.T.set_point_good Pr D L P nch HW F Cm X C₂ S i hg π hπ
  obtain ⟨g1, _, g3, g4, _, g5x, g6, bk, cont, ss, dec, eps, tie, shape, font, h2, cft⟩ := sp
  have hG2 := GlobalTheory.T.admG2_twist_setup Pr D L P nch HW F Cm X C₂ S hJ.choose hJ.choose_spec i
  have hG5 := GlobalTheory.T.admG5_setup Pr D L P nch HW F Cm X C₂ S i hg π hπ
  obtain ⟨lc, lr⟩ := GlobalTheory.T.lift_column_row_setup Pr D L P nch HW F Cm X C₂ S i hTw hg hR hSp
  have hH0 := GlobalTheory.T.admH0_setup Pr D L P nch HW F Cm X C₂ S i hTw hg hR hSp π hπ
  obtain ⟨sub, acont, a56⟩ := GlobalTheory.T.ambient_sub_continuity_setup Pr D L P nch HW F Cm X C₂ S i hg π hπ
  obtain ⟨l51, l52, _⟩ := GlobalTheory.charpoly_span_and_hom_relations_of_admissible D i (X.r i) (X.ρ i) π g1
  obtain ⟨unr, dual, t2, aw, fil, h1f, a51, _⟩ := hPt π hπ
  have blk := (hRest i hg π hπ).block
  obtain ⟨M0, h0, jtb⟩ := hTB i hR π
  have tb9 : TruncatedSeriesCountingIdentities.admTB i (X.r i) π (X.cB i) :=
    GlobalTheory.T.localBlochKatoCondition_of_wachModules D HW F i (X.r i) (X.ρ i) π M0 h0 (X.cB i)
      (GlobalTheory.T.theorem_tb_of_local_blochKato_duality_euler Pr.bk Pr.tate Pr.euler D HW F Cm) (GlobalTheory.T.crystallineLatticeWachModuleExists_proof D HW F Cm) (GlobalTheory.crysOnCond_all D HW F) font jtb
  have tb : EmbeddingTypes.admTB i (X.r i) π (X.dc i) (X.cB i) := fun w hw _ C hC => tb9 w hw C hC
  have bka : LargeLevelLemmas.BlochKatoAnnihilators i := GlobalTheory.T.blochKatoAnnihilator_all_of_tateDuality_eulerChar Pr.bk Pr.tate Pr.euler D i
  have fin : LargeLevelLemmas.tateH1FinitenessAtPlacesOver i := GlobalTheory.T.tateFinitenessAll_of_localTateDuality Pr.tate D i
  exact ⟨g1, hG2, g3, g4, hG5, g5x, g6, a56, a51, l51, l52, ⟨bk, bka⟩, lc, lr, hH0, tb, unr, cont, ss, dec, eps, tie,
    shape, font, h2, fin, cft, blk, dual, t2, aw, fil, h1f, sub, acont, hType _⟩
end GlobalTheory.NLink
