-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PosYGlobal.radical_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:08:56.293722+00:00
-- url     : https://prove2.me/submissions/8f270845-0d05-44cf-8cdd-8ddd725f443d

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
import Theorems.hex_8e.hex_6f.Thm_GlobalTheory_CompanionTheory_PosYGlobal_perpD_anti
import Theorems.hex_c4.hex_06.Thm_GlobalTheory_CompanionTheory_PosYGlobal_perpD_flip
import Theorems.hex_8c.hex_59.Thm_GlobalTheory_CompanionTheory_PosYGlobal_stb_sup
import Theorems.hex_4f.hex_c8.Thm_GlobalTheory_CompanionTheory_PosYGlobal_stb_perpD
import Theorems.hex_f3.hex_90.Thm_GlobalTheory_CompanionTheory_PosYGlobal_stb_inf
import Theorems.hex_13.hex_29.Thm_GlobalTheory_CompanionTheory_PosYGlobal_iso_of_le
import Theorems.hex_94.hex_b5.Thm_GlobalTheory_CompanionTheory_PosYGlobal_sle_of_le
import Theorems.hex_4c.hex_09.Thm_GlobalTheory_CompanionTheory_PosYGlobal_orth_of_comp
import Theorems.hex_78.hex_7c.Thm_GlobalTheory_CompanionTheory_PosYGlobal_comp_of_orth
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PosYGlobal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {d : GL (Fin n) E} {m : ℕ} {Wof : (Fin m → SignType) → Submodule E (Fin n → E)}
namespace GlobalTheory.CompanionTheory.PosYGlobal
theorem _root_.solution (hiso : ∀ e, IsoStab d (Wof e)) (hu : ∀ W, IsoStab d W → ∃! e, Wof e = W)
    (hmeet : ∀ e e', Wof (sMeet e e') = Wof e ⊓ Wof e') (hmono : ∀ e e', SLe e e' → Wof e ≤ Wof e')
    (e e' : Fin m → SignType) :
    (Wof e ⊔ Wof e') ⊓ perpD (conjE E) d (Wof e ⊔ Wof e') = Wof (sJoin e e') := by
  set j := sJoin e e' with hj
  set S := Wof e ⊔ Wof e' with hS
  have hSs : Stb d S := stb_sup (hiso e).1 (hiso e').1
  have hCe : Comp j e := by
    intro i
    simp only [hj, sJoin]
    generalize e i = a
    generalize e' i = b
    revert a b
    decide
  have hCe' : Comp j e' := by
    intro i
    simp only [hj, sJoin]
    generalize e i = a
    generalize e' i = b
    revert a b
    decide

  have hJS : Wof j ≤ S := by
    have hT : Wof (sMeet e j) ⊔ Wof (sMeet e' j) ≤ Wof j := by
      rw [hmeet, hmeet]
      exact sup_le inf_le_right inf_le_right
    have hTs : Stb d (Wof (sMeet e j) ⊔ Wof (sMeet e' j)) := stb_sup (hiso _).1 (hiso _).1
    obtain ⟨h, hh, -⟩ := hu _ (iso_of_le (hiso j) hTs hT)
    have h1 : SLe (sMeet e j) h := sle_of_le hiso hu hmeet (hh ▸ le_sup_left)
    have h2 : SLe (sMeet e' j) h := sle_of_le hiso hu hmeet (hh ▸ le_sup_right)
    have h3 : SLe j h := by
      intro i hi
      have key : (sMeet e j i ≠ 0 ∧ sMeet e j i = j i) ∨ (sMeet e' j i ≠ 0 ∧ sMeet e' j i = j i) := by
        revert hi
        simp only [hj, sJoin, sMeet]
        generalize e i = a
        generalize e' i = b
        revert a b
        decide
      rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [h1 i k1, k2]
      · rw [h2 i k1, k2]
    calc Wof j ≤ Wof h := hmono _ _ h3
      _ = _ := hh
      _ ≤ S := by
        rw [hmeet, hmeet]
        exact sup_le_sup inf_le_left inf_le_left
  have hJP : Wof j ≤ perpD (conjE E) d S :=
    perpD_flip (hiso j).1 (sup_le (perpD_flip (hiso e).1 (orth_of_comp hiso hmono hCe))
      (perpD_flip (hiso e').1 (orth_of_comp hiso hmono hCe')))
  have hS0 : IsoStab d (S ⊓ perpD (conjE E) d S) :=
    ⟨stb_inf hSs (stb_perpD hSs), inf_le_right.trans (perpD_anti d inf_le_left)⟩
  obtain ⟨g, hg, -⟩ := hu _ hS0
  have hjg : SLe j g := sle_of_le hiso hu hmeet (hg ▸ le_inf hJS hJP)
  have hgS : Wof g ≤ S := hg ▸ inf_le_left
  have hgP : Wof g ≤ perpD (conjE E) d S := hg ▸ inf_le_right
  have hCg : Comp g e := comp_of_orth hiso hu hmeet (hgP.trans (perpD_anti d le_sup_left))
  have hCg' : Comp g e' := comp_of_orth hiso hu hmeet (hgP.trans (perpD_anti d le_sup_right))
  have hgj : SLe g j := by
    intro i hi
    by_cases hji : j i = 0
    · exfalso
      by_cases hz : e i = 0 ∧ e' i = 0
      · let f : Fin m → SignType := Pi.single i (-(g i))
        have hf : ∀ k, f k ≠ 0 → k = i := fun k hk => by
          by_contra hne
          exact hk (Pi.single_eq_of_ne hne _)
        have c1 : Comp e f := fun k hk hfk => absurd (hf k hfk ▸ hz.1) hk
        have c2 : Comp e' f := fun k hk hfk => absurd (hf k hfk ▸ hz.2) hk
        have o : S ≤ perpD (conjE E) d (Wof f) :=
          sup_le (orth_of_comp hiso hmono c1) (orth_of_comp hiso hmono c2)
        have c3 : Comp g f := comp_of_orth hiso hu hmeet (hgS.trans o)
        have hfi : f i = -(g i) := Pi.single_eq_same _ _
        have c4 := c3 i hi (by
          rw [hfi]
          revert hi
          generalize g i = c
          revert c
          decide)
        rw [hfi] at c4
        revert hi c4
        generalize g i = c
        revert c
        decide
      · have a1 := hCg i hi
        have a2 := hCg' i hi
        revert hji hz hi a1 a2
        simp only [hj, sJoin]
        generalize e i = a
        generalize e' i = b
        generalize g i = c
        revert a b c
        decide
    · exact (hjg i hji).symm
  exact le_antisymm (hg ▸ hmono _ _ hgj) (le_inf hJS hJP)
end GlobalTheory.CompanionTheory.PosYGlobal
