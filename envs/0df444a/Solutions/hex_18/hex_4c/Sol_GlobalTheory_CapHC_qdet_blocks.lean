-- Prove2me | solution 1 for GlobalTheory.CapHC.qdet_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:56:53.7299+00:00
-- url     : https://prove2.me/submissions/60f30eb6-3317-497d-a7e2-dff75fc406ab

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
import Theorems.hex_9e.hex_c0.Thm_GlobalTheory_CapHC_span_mul_right_mem
import Theorems.hex_f0.hex_d6.Thm_GlobalTheory_CapHC_glRel_restrict
import Theorems.hex_a1.hex_27.Thm_GlobalTheory_CapHC_two_block
import Theorems.hex_0e.hex_e2.Thm_GlobalTheory_CapHC_qdet_comm
import Theorems.hex_e6.hex_73.Thm_GlobalTheory_CapHC_modExp_castSucc
import Theorems.hex_07.hex_cc.Thm_GlobalTheory_CapHC_modExp_last
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_c0.hex_1c.Thm_GlobalTheory_SmGL_stdBlocks_val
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.CapHC
open Formalism.REAL
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace GlobalTheory.CapHC
theorem _root_.solution : ∀ (c : ℕ) {N : ℕ} (n : Fin c → ℕ) (h : ∑ i, n i = N) (X : Fin N → Fin N → A),
    GlRel X → ∀ u : ℂ, qdet X (u + ((N : ℂ) - 1) / 2) - (List.ofFn fun i : Fin c =>
      qdet (fun p q : Fin (n i) => X (stdBlocks n h ⟨i, p⟩) (stdBlocks n h ⟨i, q⟩))
        (u + ((n i : ℂ) - 1) / 2 - (modExp (fun i => Fin (n i)) i : ℂ) / 2)).prod ∈
      Submodule.span ℂ {y : A | ∃ (p q : Fin N) (w : A),
        blk (stdBlocks n h) p < blk (stdBlocks n h) q ∧ y = X p q * w} := by
  intro c
  induction c with
  | zero =>
    intro N n h X hX u
    have hN : N = 0 := by rw [← h]; simp
    subst hN
    have h1 : qdet X (u + (((0 : ℕ) : ℂ) - 1) / 2) = 1 := by unfold qdet qminor; simp
    rw [h1]
    simp
  | succ c ih =>
    intro N n h X hX u
    set r := ∑ i : Fin c, n (Fin.castSucc i) with hr
    set m := n (Fin.last c) with hm
    have hN : r + m = N := by rw [← h, Fin.sum_univ_castSucc]
    subst hN
    set n' : Fin c → ℕ := fun i => n (Fin.castSucc i) with hn'
    have hr' : ∑ i, n' i = r := rfl
    have hL1 : ∀ (i : Fin c) (p : Fin (n (Fin.castSucc i))),
        stdBlocks n h ⟨Fin.castSucc i, p⟩ = Fin.castAdd m (stdBlocks n' hr' ⟨i, p⟩) := by
      intro i p; apply Fin.ext; rw [stdBlocks_val, Fin.val_castAdd, stdBlocks_val]; rfl
    have hL2 : ∀ q : Fin m, stdBlocks n h ⟨Fin.last c, q⟩ = Fin.natAdd r q := by
      intro q; apply Fin.ext; rw [stdBlocks_val, Fin.val_natAdd]; rfl
    have hblkF : ∀ p : Fin r, blk (stdBlocks n h) (Fin.castAdd m p) =
        Fin.castSucc (blk (stdBlocks n' hr') p) := by
      intro p
      obtain ⟨⟨i, p0⟩, rfl⟩ := (stdBlocks n' hr').surjective p
      rw [← hL1, blk_apply, blk_apply]
    have hblkS : ∀ q : Fin m, blk (stdBlocks n h) (Fin.natAdd r q) = Fin.last c := by
      intro q; rw [← hL2, blk_apply]
    have hS : ∀ y ∈ {y : A | ∃ (p q : Fin (r + m)) (w : A),
        blk (stdBlocks n h) p < blk (stdBlocks n h) q ∧ y = X p q * w}, ∀ a : A,
        y * a ∈ {y : A | ∃ (p q : Fin (r + m)) (w : A),
          blk (stdBlocks n h) p < blk (stdBlocks n h) q ∧ y = X p q * w} := by
      rintro _ ⟨p, q, w, hpq, rfl⟩ a
      exact ⟨p, q, w * a, hpq, mul_assoc _ _ _⟩
    have hJ1 : upperSpan X ≤ Submodule.span ℂ {y : A | ∃ (p q : Fin (r + m)) (w : A),
        blk (stdBlocks n h) p < blk (stdBlocks n h) q ∧ y = X p q * w} := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, q, w, rfl⟩
      exact Submodule.subset_span ⟨_, _, w, by rw [hblkF, hblkS]; exact Fin.castSucc_lt_last _, rfl⟩
    have hJ2 : Submodule.span ℂ {y : A | ∃ (p q : Fin r) (w : A),
        blk (stdBlocks n' hr') p < blk (stdBlocks n' hr') q ∧
          y = X (Fin.castAdd m p) (Fin.castAdd m q) * w} ≤
        Submodule.span ℂ {y : A | ∃ (p q : Fin (r + m)) (w : A),
          blk (stdBlocks n h) p < blk (stdBlocks n h) q ∧ y = X p q * w} := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, q, w, hpq, rfl⟩
      exact Submodule.subset_span ⟨_, _, w, by
        rw [hblkF, hblkF]; exact Fin.castSucc_lt_castSucc_iff.2 hpq, rfl⟩
    have injC : Function.Injective (Fin.castAdd m : Fin r → Fin (r + m)) := (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
    have h3 := ih n' hr' (fun p q : Fin r => X (Fin.castAdd m p) (Fin.castAdd m q))
      (glRel_restrict hX _ injC) (u - (m : ℂ) / 2)
    have h2 := two_block X hX (u + (((r + m : ℕ) : ℂ) - 1) / 2)
    rw [(qdet_comm hX _ _).eq] at h2
    have hv : u - (m : ℂ) / 2 + ((r : ℂ) - 1) / 2 = u + (((r + m : ℕ) : ℂ) - 1) / 2 - m := by
      push_cast; ring
    rw [hv] at h3
    rw [List.ofFn_succ', List.prod_concat]
    have hF : (List.ofFn fun i : Fin c =>
        qdet (fun p q : Fin (n (Fin.castSucc i)) =>
          X (stdBlocks n h ⟨Fin.castSucc i, p⟩) (stdBlocks n h ⟨Fin.castSucc i, q⟩))
          (u + ((n (Fin.castSucc i) : ℂ) - 1) / 2 -
            (modExp (fun i => Fin (n i)) (Fin.castSucc i) : ℂ) / 2)) =
        List.ofFn fun i : Fin c =>
          qdet (fun p q : Fin (n' i) =>
            X (Fin.castAdd m (stdBlocks n' hr' ⟨i, p⟩)) (Fin.castAdd m (stdBlocks n' hr' ⟨i, q⟩)))
            (u - (m : ℂ) / 2 + ((n' i : ℂ) - 1) / 2 - (modExp (fun i => Fin (n' i)) i : ℂ) / 2) := by
      refine congrArg List.ofFn (funext fun i => ?_)
      simp only [hL1]
      congr 1
      rw [modExp_castSucc]
      push_cast
      ring
    have hSb : qdet (fun p q : Fin m => X (stdBlocks n h ⟨Fin.last c, p⟩) (stdBlocks n h ⟨Fin.last c, q⟩))
        (u + ((m : ℂ) - 1) / 2 - (modExp (fun i => Fin (n i)) (Fin.last c) : ℂ) / 2) =
        qdet (fun p q : Fin m => X (Fin.natAdd r p) (Fin.natAdd r q))
          (u + (((r + m : ℕ) : ℂ) - 1) / 2) := by
      simp only [hL2]
      congr 1
      rw [modExp_last, ← hr]
      push_cast
      ring
    rw [hF, hSb]
    refine (show ∀ (a b c d : A), a - c * d = (a - b * d) + (b - c) * d by intros; noncomm_ring)
      _ (qdet (fun p q : Fin r => X (Fin.castAdd m p) (Fin.castAdd m q))
        (u + (((r + m : ℕ) : ℂ) - 1) / 2 - m)) _ _ ▸ ?_
    exact add_mem (hJ1 h2) (span_mul_right_mem hS (hJ2 h3) _)
end GlobalTheory.CapHC
