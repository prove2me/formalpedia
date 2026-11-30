-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.PTop.pieceTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:49:43.92207+00:00
-- url     : https://prove2.me/submissions/12084515-b585-4e32-bcb4-c5acf3bd56cb

import Definitions.hex_46.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_PieceTop
import Definitions.hex_31.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsClosedRank
import Theorems.hex_46.hex_38.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PTop_isClosed_rank
import Theorems.hex_18.hex_07.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PTop_isClosed_Bz
import Theorems.hex_c4.hex_1b.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PTop_continuous_pe
import Theorems.hex_66.hex_42.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PTop_pe_conj
import Theorems.hex_94.hex_92.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PTop_aeval_conj
import Theorems.hex_11.hex_91.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PTop_rank_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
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
import Theorems.hex_42.hex_52.Thm_PositivityTheory_RgUd_T_Desc_Asm_aeval_conj
import Theorems.hex_b7.hex_fe.Thm_PositivityTheory_RgUd_T_Desc_Asm_isClosed_Bz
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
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
noncomputable section
open Matrix Polynomial Topology
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.PTop
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
variable (k)
namespace PositivityTheory.RgUd.TP.Desc.Piece.PTop
theorem _root_.solution : PieceTop k := by
  intro N q Z hZ χ D τ
  have hF : IsClosed {x : Matrix (Fin N) (Fin N) k | x ∈ Bz Z ∧ aeval x χ = 0} :=
    (isClosed_Bz Z).inter (isClosed_eq (Polynomial.continuous_aeval χ) continuous_const)
  have hft : ∀ t : Fin D.m, Continuous fun x : Matrix (Fin N) (Fin N) k =>
      ∑ j : Fin D.r, D.κ t j • pe (D.a j) x :=
    fun t => continuous_finset_sum _
      (fun j _ => (continuous_const_smul (D.κ t j)).comp (continuous_pe (D.a j)))
  have hidem : ∀ t : Fin D.m, ∀ x ∈ {x : Matrix (Fin N) (Fin N) k | x ∈ Bz Z ∧ aeval x χ = 0},
      IsIdempotentElem (∑ j : Fin D.r, D.κ t j • pe (D.a j) x) :=
    fun t x hx => (D.spec x hx.1 hx.2).2.2.2.2.2.2.2.2.1 t
  refine ⟨?_, ?_, ?_⟩
  · have h : piece D τ = {x | x ∈ Bz Z ∧ aeval x χ = 0} ∩ ⋂ t, {x | x ∈ {x : Matrix (Fin N) (Fin N) k |
        x ∈ Bz Z ∧ aeval x χ = 0} ∧ (∑ j : Fin D.r, D.κ t j • pe (D.a j) x).rank = τ t} := by
      ext x
      simp only [piece, typ, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, funext_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, fun t => ⟨⟨h1, h2⟩, h3 t⟩⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, fun t => (h3 t).2⟩
    rw [h]
    exact hF.inter (isClosed_iInter fun t => isClosed_rank hF (hft t) (hidem t) (τ t))
  · rintro g hg x ⟨hxB, hxa, hxt⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      have hga : a * g.val = g.val * a := hg a ha
      have hgi : a * (g⁻¹).val = (g⁻¹).val * a := by
        calc a * (g⁻¹).val = (g⁻¹).val * (g.val * a) * (g⁻¹).val := by rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (g⁻¹).val * (a * g.val) * (g⁻¹).val := by rw [hga]
          _ = (g⁻¹).val * a := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      calc a * (g.val * x * (g⁻¹).val) = g.val * (a * x) * (g⁻¹).val := by simp only [← mul_assoc, hga]
        _ = g.val * (x * a) * (g⁻¹).val := by rw [hxB a ha]
        _ = g.val * x * (g⁻¹).val * a := by simp only [mul_assoc, hgi]
    · rw [aeval_conj, hxa, mul_zero, zero_mul]
    · rw [← hxt]
      funext t
      simp only [typ]
      have h : ∑ j, D.κ t j • pe (D.a j) (g.val * x * (g⁻¹).val) = g.val * (∑ j, D.κ t j • pe (D.a j) x) * (g⁻¹).val := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pe_conj (D.a j) (D.ha j) hg, mul_smul_comm, smul_mul_assoc]
      rw [h, rank_conj]
  · intro x hx
    obtain ⟨hxB, hxa, -⟩ := hx
    have sp := D.spec x hxB hxa
    simp only at sp
    obtain ⟨hmul, hone, hcomm, -, -, hred, -⟩ := sp
    have hspan_mul : ∀ a b, a ∈ Submodule.span k (Set.range fun j : Fin D.r => pe (D.a j) x) →
        b ∈ Submodule.span k (Set.range fun j : Fin D.r => pe (D.a j) x) →
        a * b ∈ Submodule.span k (Set.range fun j : Fin D.r => pe (D.a j) x) := by
      intro a b ha hb
      have h1 := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at h1
      refine Submodule.span_le.2 ?_ h1
      rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨j', rfl⟩, rfl⟩
      show pe (D.a j) x * pe (D.a j') x ∈ _
      rw [hmul j j']
      exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))
    have h1mem : (1 : Matrix (Fin N) (Fin N) k) ∈ Submodule.span k (Set.range fun j : Fin D.r => pe (D.a j) x) := by
      rw [← hone]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have hle : Sx D x ≤ (Submodule.span k (Set.range fun j : Fin D.r => pe (D.a j) x)).toSubalgebra
        h1mem hspan_mul := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j, rfl⟩
    refine ⟨?_, ⟨fun y hy => ?_⟩⟩
    · intro a ha b hb
      have ha' : a ∈ Algebra.adjoin k (Set.range fun j : Fin D.r => pe (D.a j) x) := ha
      have hb' : b ∈ Algebra.adjoin k (Set.range fun j : Fin D.r => pe (D.a j) x) := hb
      have hgen : ∀ u ∈ Set.range (fun j : Fin D.r => pe (D.a j) x), Commute u b := by
        intro u hu
        refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb' ?_
        rintro _ ⟨j', rfl⟩
        obtain ⟨j, rfl⟩ := hu
        exact hcomm j j'
      exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha' (fun u hu => (hgen u hu).symm)).symm.eq
    · apply Subtype.ext
      exact hred _ (hle y.2) (hy.map (Sx D x).val)
end PositivityTheory.RgUd.TP.Desc.Piece.PTop
