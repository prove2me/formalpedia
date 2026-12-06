-- Prove2me | solution 1 for GlobalTheory.HL.GenericTerm.generic_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:27:09.726676+00:00
-- url     : https://prove2.me/submissions/aa3bd955-a517-4986-82a9-6c661dd9df2f

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLattice
import Definitions.hex_ea.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianMovePreservesFrameLatticeLevels
import Definitions.hex_7e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameMoveCharacterNeOne
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeUnipotentTranslateStandard
import Definitions.hex_93.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsCorrespond
import Definitions.hex_48.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericLocalTermsSelfDualLattices
import Theorems.hex_53.hex_0b.Thm_GlobalTheory_HL_GenericTerm_isSD_lat
import Theorems.hex_b7.hex_76.Thm_GlobalTheory_HL_GenericTerm_theta_mem
import Theorems.hex_fb.hex_38.Thm_GlobalTheory_HL_GenericTerm_mem_span_of_Mof
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_HL_CoordExist_exists_coord
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_HL_CoordInnerFst_transport
import Theorems.hex_5b.hex_6f.Thm_GlobalTheory_HL_CoordInnerSnd_mem_lat
import Theorems.hex_11.hex_86.Thm_GlobalTheory_HL_CoordInnerSnd_transport
import Theorems.hex_80.hex_ea.Thm_GlobalTheory_HL_CoordTermWt_fam_mem
import Theorems.hex_f8.hex_56.Thm_GlobalTheory_HL_CoordTermWt_lat_span
import Theorems.hex_48.hex_d0.Thm_GlobalTheory_HL_CoordTermWt_terms_correspond
import Theorems.hex_07.hex_a2.Thm_GlobalTheory_HL_CoordTermWt_th_ne
import Theorems.hex_7a.hex_59.Thm_GlobalTheory_HL_CoordTerm_grp_e
import Theorems.hex_fc.hex_39.Thm_GlobalTheory_HL_CoordTerm_inTh_iff
import Theorems.hex_12.hex_17.Thm_GlobalTheory_HL_CoordTerm_isTermW_iff
import Theorems.hex_7f.hex_2c.Thm_GlobalTheory_HL_CoordTerm_mem_lat
import Theorems.hex_f4.hex_e5.Thm_GlobalTheory_HL_CoordTerm_mem_smulLat
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport
import Theorems.hex_a4.hex_39.Thm_GlobalTheory_HL_FrameLift_lift
import Theorems.hex_b6.hex_07.Thm_GlobalTheory_HL_MoveSame_indep
import Theorems.hex_51.hex_ed.Thm_GlobalTheory_HL_StdLat_mem_lat
import Theorems.hex_e1.hex_15.Thm_GlobalTheory_HL_TermBasic_map_mem
import Theorems.hex_4c.hex_51.Thm_GlobalTheory_HL_TermBasic_map_mem_iff
import Theorems.hex_22.hex_62.Thm_GlobalTheory_HL_TermBasic_self_mem
import Theorems.hex_84.hex_b1.Thm_GlobalTheory_HL_TermBasic_spanTo_top
import Theorems.hex_4c.hex_98.Thm_GlobalTheory_HL_TermBasic_sub_mem
import Theorems.hex_2e.hex_19.Thm_GlobalTheory_HL_WitIndep_th_ne
import Theorems.hex_b9.hex_6f.Thm_GlobalTheory_LocOver_TermLat_datum_of_lattice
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
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.GenericTerm
namespace GlobalTheory.HL.GenericTerm
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (LocNG.theta M) → ∀ (f f' : Fin (r + 1) → V), (∃ n ∈ P.A.N, f = fun b => n (P.A.f b)) → (∃ n' ∈ P.B.N, f' = fun b => n' (P.B.f b)) → ∀ Λ : Submodule M.L.O V, ((H.IsSelfDual Λ ∧ Λ.FG ∧ (∀ i, H.MMfam (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) i ∈ Λ) ∧ ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)) ↔ ∃ d : LocNG.Datum P, LocNG.IsTermOver P d (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) ∧ ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)) ∧ ∀ d d' : LocNG.Datum P, LocNG.IsTermOver P d (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) → LocNG.IsTermOver P d' (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) → d = d' := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r k P hrk hP f f' hf hf' Λ
  letI := hM.loc
  haveI := hM.char0
  obtain ⟨S, ⟨c⟩⟩ := CoordExist.exists_coord M hM H r k P hrk hP
  obtain ⟨hth, hNA, hNB, -, -, -, -, -, -⟩ := CoordUnip.transport M hM H r k P S c
  have hTL := GlobalTheory.LocOver.TermLat.datum_of_lattice M hM H r k P hrk hP
  have hθ : LocNG.theta M ≠ 0 := by rw [hth]; exact CoordTermWt.th_ne S
  refine ⟨⟨fun hL => ?_, fun hR => ?_⟩, fun d d' hd hd' => ?_⟩
  rotate_left
  ·
    obtain ⟨d, hd, hbb⟩ := hR
    obtain ⟨hT, -, -⟩ := hTL.1 d _ hd
    obtain ⟨hsd, hfr, hfr', -, -, hadm⟩ := hT
    refine ⟨hsd, hsd.1, ?_, hbb⟩
    refine (CoordTermWt.fam_mem (H := H) _ Λ).2 ⟨hfr.1.1, fun b => ?_⟩
    rcases hs : M.split with _ | g
    · have h1 : LocNG.theta M = 1 := by simp [LocNG.theta, hs]
      rw [h1, inv_one, map_one, one_smul]
      exact Λ.sub_mem (hfr'.1.1 b) (hfr.1.1 b)
    · have h1 : LocNG.theta M = (g.q : F) := by simp [LocNG.theta, hs]
      obtain ⟨y, hy, e⟩ := (CoordTerm.mem_smulLat (H := H) _ Λ _).1 ((hadm g hs).2.2 b)
      show algebraMap F E (LocNG.theta M)⁻¹ • (f' b - f b) ∈ Λ
      rw [show f' b - f b = _ from e, smul_smul, ← map_mul, ← h1, inv_mul_cancel₀ hθ, map_one, one_smul]
      exact hy
  ·
    exact hTL.2 d d' _ _ hd hd' rfl rfl (fun _ _ => rfl)
  · obtain ⟨hsd, -, hmm, hbb⟩ := hL
    obtain ⟨n0, hn0, rfl⟩ := hf
    obtain ⟨n0', hn0', rfl⟩ := hf'

    have hg : ∀ a (j : Fin r), hf M.L S.Hm (S.f a) (S.f j.castSucc) = 0 := fun a j => by
      simp [S.gram, Fin.castSucc_ne_last]
    have hg' : ∀ a (j : Fin r), hf M.L S.Hm (S.f' a) (S.f' j.castSucc) = 0 := fun a j => by
      simp [S.gram', Fin.castSucc_ne_last]
    have hN : c.grp n0 ∈ S.N := (hNA n0).1 hn0
    have hN' : c.grp n0' ∈ S.N' := (hNB n0').1 hn0'
    have hNf : ∀ b, c.grp n0 (S.f b) = c.e (n0 (P.A.f b)) := fun b => by rw [c.f_eq, CoordTerm.grp_e]
    have hNf' : ∀ b, c.grp n0' (S.f' b) = c.e (n0' (P.B.f b)) := fun b => by
      rw [c.f'_eq, CoordTerm.grp_e]
    set t : Term V M r := ⟨Λ, fun b => n0 (P.A.f b), fun b => n0' (P.B.f b), P.A.T, P.B.T⟩ with ht
    obtain ⟨hfm, hdm⟩ := (CoordTermWt.fam_mem (H := H) t Λ).1 hmm
    have hfm' : ∀ b, n0' (P.B.f b) ∈ Λ := fun b => by
      have h1 : n0' (P.B.f b) = n0 (P.A.f b) +
          algebraMap F E (LocNG.theta M) • (algebraMap F E (LocNG.theta M)⁻¹ • (t.f' b - t.f b)) := by
        rw [smul_smul, ← map_mul, mul_inv_cancel₀ hθ, map_one, one_smul]
        simp [ht]
      rw [h1]
      exact Λ.add_mem (hfm b) (Λ.smul_mem (⟨_, theta_mem M⟩ : M.L.O) (hdm b))
    have hli := MoveSame.indep S hN hN'
    have hsdc := isSD_lat c Λ hsd

    have hMc : ∀ y ∈ Λ, y ∈ Submodule.span E (Set.range (H.MMfam t)) →
        c.e y ∈ S.Mof (fun b => c.grp n0 (S.f b)) (fun b => c.grp n0' (S.f' b)) := by
      intro y hy hyE
      have hyO : y ∈ Submodule.span M.L.O (Set.range (H.MMfam t)) := by
        by_contra h
        exact hbb ⟨y, hy, hyE, h⟩
      have e1 : (fun b => c.grp n0 (S.f b)) = fun b => c.e (t.f b) := funext hNf
      have e2 : (fun b => c.grp n0' (S.f' b)) = fun b => c.e (t.f' b) := funext hNf'
      rw [e1, e2, ← CoordTermWt.lat_span c t]
      exact (CoordTerm.mem_lat c _ y).2 hyO
    have hfE := ((CoordTermWt.fam_mem (H := H) t (Submodule.span E (Set.range (H.MMfam t)))).1
      (fun i => Submodule.subset_span ⟨i, rfl⟩))
    have htr : ∀ x, (x ∈ c.lat Λ ∧ x ∈ S.spanTo S.f (r + 1)) ↔
        x ∈ Submodule.span M.L.O (Set.range fun b => c.grp n0 (S.f b)) := by
      intro x
      constructor
      · rintro ⟨hx, hxs⟩
        have hx' : (c.grp n0).symm x ∈ S.spanTo S.f (r + 1) :=
          (TermBasic.map_mem_iff hg hN (r + 1) _).1 (by simpa using hxs)
        rw [TermBasic.spanTo_top] at hx'
        obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx'
        have hxα : x = ∑ i, α i • c.grp n0 (S.f i) := by
          have := congrArg (c.grp n0) hα
          simpa [map_sum, map_smul] using this.symm
        obtain ⟨y, rfl⟩ := c.e.surjective x
        have hy : y ∈ Λ := (CoordTerm.mem_lat c Λ y).1 hx
        have hyα : y = ∑ i, α i • t.f i := by
          apply c.e.injective
          rw [hxα, map_sum]
          simp only [map_smul, hNf]
          rfl
        have hyE : y ∈ Submodule.span E (Set.range (H.MMfam t)) := by
          rw [hyα]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hfE.1 i)
        refine (mem_span_of_Mof S hli (hMc y hy hyE)).1 ?_
        rw [hxα]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · intro hx
        refine ⟨(Submodule.span_le.2 ?_) hx, ?_⟩
        · rintro _ ⟨b, rfl⟩
          show c.grp n0 (S.f b) ∈ c.lat Λ
          rw [hNf, CoordTerm.mem_lat]
          exact hfm b
        · have h1 : Submodule.span M.L.O (Set.range fun b => c.grp n0 (S.f b)) ≤
              (S.spanTo S.f (r + 1)).restrictScalars M.L.O := by
            refine Submodule.span_le.2 ?_
            rintro _ ⟨b, rfl⟩
            exact TermBasic.map_mem hg hN (r + 1) (TermBasic.self_mem S S.f b.2)
          exact h1 hx
    have htr' : ∀ x, (x ∈ c.lat Λ ∧ x ∈ S.spanTo S.f' (r + 1)) ↔
        x ∈ Submodule.span M.L.O (Set.range fun b => c.grp n0' (S.f' b)) := by
      intro x
      constructor
      · rintro ⟨hx, hxs⟩
        have hx' : (c.grp n0').symm x ∈ S.spanTo S.f' (r + 1) :=
          (TermBasic.map_mem_iff hg' hN' (r + 1) _).1 (by simpa using hxs)
        rw [TermBasic.spanTo_top] at hx'
        obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx'
        have hxα : x = ∑ i, α i • c.grp n0' (S.f' i) := by
          have := congrArg (c.grp n0') hα
          simpa [map_sum, map_smul] using this.symm
        obtain ⟨y, rfl⟩ := c.e.surjective x
        have hy : y ∈ Λ := (CoordTerm.mem_lat c Λ y).1 hx
        have hyα : y = ∑ i, α i • t.f' i := by
          apply c.e.injective
          rw [hxα, map_sum]
          simp only [map_smul, hNf']
          rfl
        have hyE : y ∈ Submodule.span E (Set.range (H.MMfam t)) := by
          rw [hyα]
          refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
          have h1 : t.f' i = t.f i +
              algebraMap F E (LocNG.theta M) • (algebraMap F E (LocNG.theta M)⁻¹ • (t.f' i - t.f i)) := by
            rw [smul_smul, ← map_mul, mul_inv_cancel₀ hθ, map_one, one_smul]
            abel
          rw [h1]
          exact Submodule.add_mem _ (hfE.1 i) (Submodule.smul_mem _ _ (hfE.2 i))
        refine (mem_span_of_Mof S hli (hMc y hy hyE)).2 ?_
        rw [hxα]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · intro hx
        refine ⟨(Submodule.span_le.2 ?_) hx, ?_⟩
        · rintro _ ⟨b, rfl⟩
          show c.grp n0' (S.f' b) ∈ c.lat Λ
          rw [hNf', CoordTerm.mem_lat]
          exact hfm' b
        · have h1 : Submodule.span M.L.O (Set.range fun b => c.grp n0' (S.f' b)) ≤
              (S.spanTo S.f' (r + 1)).restrictScalars M.L.O := by
            refine Submodule.span_le.2 ?_
            rintro _ ⟨b, rfl⟩
            exact TermBasic.map_mem hg' hN' (r + 1) (TermBasic.self_mem S S.f' b.2)
          exact h1 hx

    obtain ⟨A, hA, n₁, hn₁, hn₁f, e1⟩ :=
      FrameLift.lift M.L r k S S.f S.es (Or.inl ⟨rfl, rfl⟩) (c.lat Λ) hsdc _ hN htr
    obtain ⟨A', hA', n₁', hn₁', hn₁f', e1'⟩ :=
      FrameLift.lift M.L r k S S.f' S.es' (Or.inr ⟨rfl, rfl⟩) (c.lat Λ) hsdc _ hN' htr'
    have hW : S.IsTermW (A, A', S.graphOf (c.lat Λ)) (c.lat Λ) n₁ n₁' := by
      refine ⟨hA, hA', hn₁, hn₁', e1, e1', fun b => ?_, rfl⟩
      rw [hn₁f, hn₁f', hNf, hNf', ← map_sub, CoordTerm.inTh_iff, ← hth, CoordTerm.mem_smulLat]
      refine ⟨_, hdm b, ?_⟩
      rw [smul_smul, ← map_mul, mul_inv_cancel₀ hθ, map_one, one_smul]
    obtain ⟨d, hd⟩ := (CoordTermWt.terms_correspond M hM H r k P S c).2.2 _ _ ⟨(n₁, n₁'), hW⟩
    have hW2 : S.IsTermW (c.dat d) (c.lat Λ) (c.grp (c.grp.symm n₁)) (c.grp (c.grp.symm n₁')) := by
      rw [← hd, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      exact hW
    obtain ⟨hto, -⟩ := (CoordTerm.isTermW_iff M hM H r k P S c d _ _ Λ).2 hW2
    have e3 : (fun b => (c.grp.symm n₁) (P.A.f b)) = fun b => n0 (P.A.f b) :=
      funext fun b => c.e.injective (by
        rw [← CoordTerm.grp_e, MulEquiv.apply_symm_apply, ← c.f_eq, hn₁f, hNf])
    have e4 : (fun b => (c.grp.symm n₁') (P.B.f b)) = fun b => n0' (P.B.f b) :=
      funext fun b => c.e.injective (by
        rw [← CoordTerm.grp_e, MulEquiv.apply_symm_apply, ← c.f'_eq, hn₁f', hNf'])
    rw [e3, e4] at hto
    exact ⟨d, hto, hbb⟩
end GlobalTheory.HL.GenericTerm
