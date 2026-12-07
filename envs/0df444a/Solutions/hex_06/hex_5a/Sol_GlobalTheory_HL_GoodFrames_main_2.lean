-- Prove2me | solution 2 for GlobalTheory.HL.GoodFrames.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:37:59.786496+00:00
-- url     : https://prove2.me/submissions/a943c4e2-e9e8-4c15-b6f8-e645b79db22c

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportUnitaryMass
import Definitions.hex_9a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairCoordinatesTransportInnerData
import Definitions.hex_93.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsCorrespond
import Definitions.hex_f9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesLocalHeightEqResidueCard
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_fb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToLePerp
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_97.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetFrameClassProperties
import Definitions.hex_f3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTerms
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitEntries
import Definitions.hex_f8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfMulVec
import Definitions.hex_f7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericLocalTermsSelfDualLatticesStatement
import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryComplementMovesHermitianTermsStatement
import Definitions.hex_8d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDataWithTermSingleOrbitPrimeToStatement
import Definitions.hex_bb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianOrbitUniqueLatticeIntegralFrames
import Theorems.hex_c4.hex_ea.Thm_GlobalTheory_HL_GoodFrames_Mof_eq_span
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7d.hex_1b.Thm_GlobalTheory_CommonDenominator_main
import Theorems.hex_75.hex_a5.Thm_GlobalTheory_FlagUnipotent_main
import Theorems.hex_c5.hex_40.Thm_GlobalTheory_FrameAct_stabiliser_acts_on_terms
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_FrameGram_main
import Theorems.hex_b0.hex_2d.Thm_GlobalTheory_FrameLevel_main
import Theorems.hex_2d.hex_66.Thm_GlobalTheory_HL_CompLat_main
import Theorems.hex_c5.hex_55.Thm_GlobalTheory_HL_ComplAct_main
import Theorems.hex_92.hex_99.Thm_GlobalTheory_HL_ComplMove_main
import Theorems.hex_82.hex_30.Thm_GlobalTheory_HL_CoordDatum_transport
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_HL_CoordExist_exists_coord
import Theorems.hex_fd.hex_36.Thm_GlobalTheory_HL_CoordGood_main
import Theorems.hex_17.hex_a4.Thm_GlobalTheory_HL_CoordHeight_Dm_eq
import Theorems.hex_78.hex_39.Thm_GlobalTheory_HL_CoordHeight_height_eq
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_HL_CoordInnerFst_transport
import Theorems.hex_11.hex_86.Thm_GlobalTheory_HL_CoordInnerSnd_transport
import Theorems.hex_9a.hex_ba.Thm_GlobalTheory_HL_CoordMass_transport
import Theorems.hex_14.hex_94.Thm_GlobalTheory_HL_CoordTermWt_map_span
import Theorems.hex_48.hex_d0.Thm_GlobalTheory_HL_CoordTermWt_terms_correspond
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_HL_FrameClass_frame_classes
import Theorems.hex_ad.hex_11.Thm_GlobalTheory_HL_FrameClass_refl_mem
import Theorems.hex_89.hex_cc.Thm_GlobalTheory_HL_FrameOnto_unipotent_onto
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_HL_FrameStabLat_main
import Theorems.hex_ea.hex_86.Thm_GlobalTheory_HL_FrameStabLat_map_span
import Theorems.hex_cd.hex_f8.Thm_GlobalTheory_HL_FrameStabLat_span_le
import Theorems.hex_03.hex_9e.Thm_GlobalTheory_HL_Gluing_main
import Theorems.hex_6e.hex_e5.Thm_GlobalTheory_HL_GoodClass_mem_cls
import Theorems.hex_73.hex_1c.Thm_GlobalTheory_HL_GoodClass_one_class
import Theorems.hex_2b.hex_20.Thm_GlobalTheory_HL_MoveWit_main
import Theorems.hex_b9.hex_9d.Thm_GlobalTheory_HL_PrimeToOrbit_main
import Theorems.hex_92.hex_4f.Thm_GlobalTheory_HL_StabConj_main
import Theorems.hex_75.hex_76.Thm_GlobalTheory_HL_TermBasic_term_basic
import Theorems.hex_5a.hex_30.Thm_GlobalTheory_HL_UnimodSplit_main
import Theorems.hex_ef.hex_d8.Thm_GlobalTheory_HL_UnimodTerm_le_of_M_eq
import Theorems.hex_42.hex_79.Thm_GlobalTheory_HL_UnimodTerm_term_unique
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_c5.hex_42.Thm_GlobalTheory_PowMulMemOrder_main
import Theorems.hex_43.hex_3e.Thm_GlobalTheory_PowSmulMem_main
import Theorems.hex_16.hex_e9.Thm_GlobalTheory_T_generic_local_terms_selfDual_lattices
import Theorems.hex_15.hex_b1.Thm_GlobalTheory_T_hermitianData_with_term_single_orbit_primeTo
import Theorems.hex_b4.hex_9b.Thm_GlobalTheory_T_unitaryComplement_moves_hermitianTerms
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.GoodFrames
namespace GlobalTheory.HL.GoodFrames
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), 4 * r + 7 ≤ k → Module.finrank E V = k + 2 * r + 1 → P.RelG (LocNG.theta M) → P.PrimeTo → ∀ (A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E), (∀ a b, b < a → A a b = 0 ∧ A' a b = 0) → (∀ a, A a a = 1 ∧ A' a a = 1) → (∀ a b, A a b ∈ M.L.O ∧ A' a b ∈ M.L.O) → ∀ (f f' : Fin (r + 1) → V), (∀ j, f j = ∑ i, A i j • P.A.f i) → (∀ j, f' j = ∑ i, A' i j • P.B.f i) → ∀ d0 : LocNG.Datum P, (∃ t, LocNG.IsTermOver P d0 t) → ∀ d : LocNG.Datum P, (LocNG.Datum.Rel d0 d → ∃! Λ : Submodule M.L.O V, LocNG.IsTermOver P d (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) ∧ ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)) ∧ ((∃ t, LocNG.IsTermOver P d t) → LocNG.Datum.Rel d0 d) := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r k P hk hdim hrel hpt A A' hAt hAd hAi f f' hf hf' d0 hd0 d
  haveI := hM.loc
  haveI := hM.char0
  obtain ⟨S, ⟨c⟩⟩ := GlobalTheory.HL.CoordExist.exists_coord M hM H r k P hdim hrel
  have hsplit : M.split = none := hpt.1
  obtain ⟨hgg, hvG, -⟩ := (GlobalTheory.HL.CoordHeight.height_eq M hM H r k P S c).2.2 hpt
  have ha : S.a = 0 := by simp [GlobalTheory.HL.Frames.a, GlobalTheory.HL.Frames.vth, hgg, hvG]
  have hth : S.th = 1 := by simp [GlobalTheory.HL.Frames.th, hgg]
  obtain ⟨-, -, -, -, hD, -⟩ := GlobalTheory.FrameBasic.main M.L r k S
  have hDu : ∀ l, S.D l ≠ 0 → S.D l ∈ M.L.O ∧ ∃ y ∈ M.L.O, S.D l * y = 1 := by
    intro l hl
    by_cases h0 : l = 0
    · have e : S.D l = 1 := by
        subst h0
        unfold GlobalTheory.HL.Frames.D GlobalTheory.HL.lead
        exact Matrix.det_isEmpty (n := Fin 0)
      rw [e]
      exact ⟨M.L.O.one_mem, 1, M.L.O.one_mem, mul_one 1⟩
    · have hmem : (l : ℕ) ∈ P.ends := by
        unfold LocNG.FPair.ends
        simp only [Finset.mem_filter, Finset.mem_range]
        rw [GlobalTheory.HL.CoordHeight.Dm_eq c]
        exact ⟨l.2, Nat.one_le_iff_ne_zero.mpr fun h => h0 (Fin.ext h), hD l hl⟩
      have := hpt.2.2 _ hmem
      rwa [GlobalTheory.HL.CoordHeight.Dm_eq c] at this
  have hTC := GlobalTheory.HL.CoordTermWt.terms_correspond M hM H r k P S c
  have hDT := GlobalTheory.HL.CoordDatum.transport M hM H r k P S c
  have hMT := GlobalTheory.HL.CoordMass.transport M hM H r k P S c
  have hNT := GlobalTheory.HL.CoordUnip.transport M hM H r k P S c

  have hfc : ∀ j, c.e (f j) = ∑ i, A i j • S.f i := by
    intro j; rw [hf j, map_sum]; simp [c.f_eq]
  have hfc' : ∀ j, c.e (f' j) = ∑ i, A' i j • S.f' i := by
    intro j; rw [hf' j, map_sum]; simp [c.f'_eq]
  have hfN : ∃ n ∈ P.A.N, f = fun b => n (P.A.f b) := by
    obtain ⟨n, hn, hne⟩ := ((GlobalTheory.HL.FrameOnto.unipotent_onto M.L r k S).2.2 A
      ⟨fun i j h => (hAt i j h).1, fun i => (hAd i).1⟩).1
    refine ⟨c.grp.symm n, (hNT.2.1 _).2 (by simpa using hn), ?_⟩
    funext b
    apply c.e.injective
    change c.e (f b) = c.e (c.e.symm (n (c.e (P.A.f b))))
    rw [LinearEquiv.apply_symm_apply, ← c.f_eq, hne b, hfc b]
  have hf'N : ∃ n ∈ P.B.N, f' = fun b => n (P.B.f b) := by
    obtain ⟨n, hn, hne⟩ := ((GlobalTheory.HL.FrameOnto.unipotent_onto M.L r k S).2.2 A'
      ⟨fun i j h => (hAt i j h).2, fun i => (hAd i).2⟩).2
    refine ⟨c.grp.symm n, (hNT.2.2.1 _).2 (by simpa using hn), ?_⟩
    funext b
    apply c.e.injective
    change c.e (f' b) = c.e (c.e.symm (n (c.e (P.B.f b))))
    rw [LinearEquiv.apply_symm_apply, ← c.f'_eq, hne b, hfc' b]

  set fc : Fin (r + 1) → S.V := fun b => c.e (f b) with hfcdef
  set fc' : Fin (r + 1) → S.V := fun b => c.e (f' b) with hfc'def
  have hAi1 : GlobalTheory.HL.IsIntM M.L A := fun i j => (hAi i j).1
  have hAi2 : GlobalTheory.HL.IsIntM M.L A' := fun i j => (hAi i j).2
  have hcls : (fc, fc') ∈ S.frameCls S.f S.f' :=
    GlobalTheory.HL.GoodClass.mem_cls S hgg S.f S.f' (fc, fc')
      ⟨fun i j h => (hAt i j h).1, fun i => (hAd i).1⟩ ⟨fun i j h => (hAt i j h).2, fun i => (hAd i).2⟩
      hAi1 hAi2 hfc hfc'
  have hMof : S.Mof fc fc' = S.Mof S.f S.f' :=
    ((GlobalTheory.HL.FrameClass.frame_classes M.L r k S S.f S.f').2.1 _ hcls).2
  have hMM : ∀ Λ : Submodule M.L.O V,
      H.MMfam (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) = Sum.elim f f' := by
    intro Λ; simp [HermSp.MMfam, hsplit]
  have hmemlat : ∀ (Λ : Submodule M.L.O V) (v : V), c.e v ∈ c.lat Λ ↔ v ∈ Λ := by
    intro Λ v
    constructor
    · rintro ⟨w, hw, e⟩
      have : w = v := c.e.injective e
      rwa [← this]
    · intro hv; exact ⟨v, hv, rfl⟩
  have hlatspan : c.lat (Submodule.span M.L.O (Set.range (Sum.elim f f'))) =
      Submodule.span M.L.O (Set.range (Sum.elim fc fc')) := by
    rw [Coord.lat, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext x
    cases x <;> rfl
  have hst : ∀ g : Fin (r + 1) → S.V, S.spanTo g (r + 1) = Submodule.span E (Set.range g) := by
    intro g
    have hs : {i : Fin (r + 1) | (i : ℕ) < r + 1} = Set.univ := by ext i; simpa using i.2
    rw [Frames.spanTo, hs, Set.image_univ]
  have hME : ∀ v : V, c.e v ∈ S.ME ↔ v ∈ Submodule.span E (Set.range (Sum.elim f f')) := by
    have e1 : S.ME = Submodule.span E (Set.range (Sum.elim fc fc')) := by
      rw [Frames.ME, hst, hst, ← Submodule.span_union, ← Set.Sum.elim_range,
        ← Submodule.span_span_of_tower M.L.O E (Set.range (Sum.elim S.f S.f')),
        ← Submodule.span_span_of_tower M.L.O E (Set.range (Sum.elim fc fc')),
        ← Mof_eq_span S hth, ← Mof_eq_span S hth, hMof]
    have e2 : Submodule.span E (Set.range (Sum.elim fc fc')) =
        (Submodule.span E (Set.range (Sum.elim f f'))).map (c.e : V →ₗ[E] S.V) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 2
      funext x
      cases x <;> rfl
    intro v
    rw [e1, e2, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

  have hKM : ∀ Λ : Submodule M.L.O V,
      ((∀ i, H.MMfam (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) i ∈ Λ) ∧
        ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)) ↔
      S.sat (c.lat Λ) = S.Mof fc fc' := by
    intro Λ
    rw [Mof_eq_span S hth, ← hlatspan]
    simp only [LocNG.BBne, hMM, not_exists, not_and, not_not]
    constructor
    · rintro ⟨hin, hbb⟩
      ext x
      obtain ⟨v, rfl⟩ := c.e.surjective x
      rw [Frames.sat, Submodule.mem_inf, Submodule.restrictScalars_mem, hmemlat, hmemlat, hME]
      constructor
      · rintro ⟨h1, h2⟩; exact hbb v h1 h2
      · intro hv
        refine ⟨(Submodule.span_le.2 ?_) hv, ?_⟩
        · rintro _ ⟨i, rfl⟩; exact hin i
        · exact Submodule.span_le_restrictScalars M.L.O E _ hv
    · intro hsat
      have hsub : ∀ v, v ∈ Submodule.span M.L.O (Set.range (Sum.elim f f')) ↔ v ∈ Λ ∧
          v ∈ Submodule.span E (Set.range (Sum.elim f f')) := by
        intro v
        rw [← hmemlat, ← hsat, Frames.sat, Submodule.mem_inf, Submodule.restrictScalars_mem, hmemlat, hME]
      refine ⟨fun i => ((hsub _).1 (Submodule.subset_span ⟨i, rfl⟩)).1, fun v h1 h2 => (hsub v).2 ⟨h1, h2⟩⟩

  have hloc := GlobalTheory.T.generic_local_terms_selfDual_lattices M hM H r k P hdim hrel f f' hfN hf'N
  have hmov := GlobalTheory.T.unitaryComplement_moves_hermitianTerms M hM H r k P hdim hrel f f' hfN hf'N

  have hex0 : ∃ Λ : Submodule M.L.O V,
      LocNG.IsTermOver P d0 (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) ∧
        ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) := by
    obtain ⟨t0, ht0⟩ := hd0
    have hT0 := (hTC.1 d0 t0 ht0).1
    obtain ⟨s, hs, hsFr⟩ := (GlobalTheory.HL.GoodClass.one_class M.L r k S hgg hDu).2.2 _
      ((GlobalTheory.HL.TermBasic.term_basic M.L r k S _ _ hT0).2.2.2.2.2.2.1)
    have hact := GlobalTheory.FrameAct.stabiliser_acts_on_terms M.L r k S (c.dat d0) _ hT0 s⁻¹ (S.St.inv_mem hs)
    have hT1 : S.IsTerm (c.dat d0) (s⁻¹ • c.lat t0.abelian₂) := hact.1
    have hFr1 : S.Fr (c.dat d0) (s⁻¹ • c.lat t0.abelian₂) = S.frameCls S.f S.f' := by
      rw [hact.2.2.2.2.1, hsFr, smul_smul, inv_mul_cancel, one_smul]
    have hBB1 := (GlobalTheory.HL.UnimodTerm.term_unique M.L r k S _ _ hT1 ha).1
    have hM1 : S.M (c.dat d0) (s⁻¹ • c.lat t0.abelian₂) = S.Mof fc fc' := by
      rw [hMof]
      have hmem : (S.fr (c.dat d0) (s⁻¹ • c.lat t0.abelian₂), S.fr' (c.dat d0) (s⁻¹ • c.lat t0.abelian₂)) ∈
          S.frameCls S.f S.f' := by
        rw [← hFr1]; exact GlobalTheory.HL.FrameClass.refl_mem S _ _
      exact ((GlobalTheory.HL.FrameClass.frame_classes M.L r k S S.f S.f').2.1 _ hmem).2
    obtain ⟨⟨Lam1, g1, g1', T1, T1'⟩, ht1, ht1l⟩ := hTC.2.1 d0 _ hT1
    obtain rfl : T1 = P.A.T := ht1.1
    obtain rfl : T1' = P.B.T := ht1.2.1
    have hsat1 : S.sat (c.lat Lam1) = S.Mof fc fc' := by
      rw [ht1l, ← hBB1, hM1]
    obtain ⟨hin, hbb⟩ := (hKM Lam1).2 hsat1
    have hbb1 : ¬ LocNG.BBne (H := H) (⟨Lam1, g1, g1', P.A.T, P.B.T⟩ : Term V M r) := fun h =>
      ((hTC.1 d0 _ ht1).2.2.1 h) (by rw [ht1l]; exact hBB1)
    obtain ⟨n1, hn1, hn1f, -⟩ := ht1.2.2.1
    obtain ⟨n1', hn1', hn1f', -⟩ := ht1.2.2.2.1
    obtain ⟨hSD, hFG, -, -⟩ := (GlobalTheory.T.generic_local_terms_selfDual_lattices M hM H r k P hdim hrel g1 g1' ⟨n1, hn1, hn1f⟩
      ⟨n1', hn1', hn1f'⟩ Lam1).1.2 ⟨d0, ht1, hbb1⟩
    obtain ⟨d1, hd1, hbb1'⟩ := (hloc Lam1).1.1 ⟨hSD, hFG, hin, hbb⟩
    have hd10 : d1 = d0 := by
      have h2 := (hTC.1 d1 _ hd1).1
      simp only at h2
      rw [ht1l] at h2
      exact hDT.1 ((GlobalTheory.HL.TermBasic.term_basic M.L r k S _ _ hT1).2.2.2.2.2.2.2 _ h2)
    subst hd10
    exact ⟨Lam1, hd1, hbb1'⟩

  have huniq : ∀ (d : LocNG.Datum P) (Λ Λ' : Submodule M.L.O V),
      (LocNG.IsTermOver P d (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) ∧
        ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)) →
      (LocNG.IsTermOver P d (⟨Λ', f, f', P.A.T, P.B.T⟩ : Term V M r) ∧
        ¬ LocNG.BBne (H := H) (⟨Λ', f, f', P.A.T, P.B.T⟩ : Term V M r)) → Λ = Λ' := by
    intro d Λ Λ' h h'
    have key : ∀ Λ : Submodule M.L.O V,
        (LocNG.IsTermOver P d (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) ∧
          ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)) →
        S.IsTerm (c.dat d) (c.lat Λ) ∧ S.M (c.dat d) (c.lat Λ) = S.Mof fc fc' := by
      intro Λ h
      obtain ⟨-, -, hin, hbb⟩ := (hloc Λ).1.2 ⟨d, h⟩
      have h2 := hTC.1 d _ h.1
      refine ⟨h2.1, ?_⟩
      have hz : S.BBzero (c.dat d) (c.lat Λ) := by
        by_contra hn; exact h.2 (h2.2.2.2 hn)
      rw [hz]; exact (hKM Λ).1 ⟨hin, hbb⟩
    obtain ⟨a1, a2⟩ := key Λ h
    obtain ⟨b1, b2⟩ := key Λ' h'
    apply hMT.2.2.1.1
    exact le_antisymm (GlobalTheory.HL.UnimodTerm.le_of_M_eq S b1 a1 ha (a2.trans b2.symm))
      (GlobalTheory.HL.UnimodTerm.le_of_M_eq S a1 b1 ha (b2.trans a2.symm))
  refine ⟨fun hR => ?_, fun ht => ?_⟩
  · obtain ⟨Λ0, h0⟩ := hex0
    obtain ⟨g, hg, hmv⟩ := hR
    have hset := (hmov g hg d0 d hmv).2
    have hmem : LocNG.img g Λ0 ∈ {Λ : Submodule M.L.O V |
        LocNG.IsTermOver P d (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) ∧
          ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)} := by
      rw [← hset]; exact ⟨Λ0, h0, rfl⟩
    exact ⟨LocNG.img g Λ0, hmem, fun Λ hΛ => huniq d _ _ hΛ hmem⟩
  · obtain ⟨t, ht⟩ := ht
    obtain ⟨t0, ht0⟩ := hd0
    exact GlobalTheory.T.hermitianData_with_term_single_orbit_primeTo M hM H r k P hdim hrel hpt d0 d t0 t ht0 ht
end GlobalTheory.HL.GoodFrames
