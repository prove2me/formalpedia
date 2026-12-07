-- Prove2me | solution 1 for GlobalTheory.Mem.LevPres.lev_type_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:31:22.6803+00:00
-- url     : https://prove2.me/submissions/0ef86532-bb2f-4438-a820-83fc8ad7a74c

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_5c.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeColPts
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockTriangularBlockIndexOfIffColBlockUTTwoBlockStatement
import Definitions.hex_0f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopBlockEqOneIffMemColHKStatement
import Definitions.hex_b6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBlockDetEqBlockDetOfSumPartitionsStatement
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftLevelCharacterTypePrimeEqColumnCharacterStatement
import Definitions.hex_7e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftResidueTwistCharacterEqResCharStatement
import Definitions.hex_e0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePrimesDisjointTwistChosenPrimesStatement
import Definitions.hex_8c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftAdelicFormLevelTypeEqColumnLevel
import Theorems.hex_38.hex_0c.Thm_P2M_GlobalTheory_Mem_LevPres_castGL_castGL_symm__06990ff4a75e
import Theorems.hex_a0.hex_4e.Thm_GlobalTheory_Mem_LevPres_castGL_St
import Theorems.hex_a0.hex_b7.Thm_GlobalTheory_Mem_LevPres_castGL_redFn
import Theorems.hex_dd.hex_e0.Thm_GlobalTheory_Mem_LevPres_castGL_blkOf
import Theorems.hex_41.hex_d4.Thm_GlobalTheory_Mem_LevPres_generalLinearGroupCastOfEq_mem_twoBlockTri_iff
import Theorems.hex_97.hex_c4.Thm_GlobalTheory_Mem_LevPres_generalLinearGroupCastOfEq_rowBlock_eq
import Theorems.hex_d5.hex_12.Thm_GlobalTheory_Mem_LevPres_generalLinearGroupCastOfEq_diagBlock_eq
import Theorems.hex_12.hex_06.Thm_GlobalTheory_Mem_LevPres_generalLinearGroupCastOfEq_twoBlock_diagBlock_eq
import Theorems.hex_73.hex_1d.Thm_GlobalTheory_Mem_LevPres_mem_J0_empty
import Theorems.hex_d7.hex_e8.Thm_GlobalTheory_Mem_LevPres_mem_colJ_iff
import Theorems.hex_8a.hex_06.Thm_P2M_GlobalTheory_Mem_LevPres_redG_apply__bc69697baa19
import Theorems.hex_e8.hex_51.Thm_P2M_GlobalTheory_Mem_LevPres_redH_apply__7e265cee70e8
import Theorems.hex_22.hex_b3.Thm_GlobalTheory_Mem_LevPres_lev_eq_of_eq
import Theorems.hex_74.hex_55.Thm_GlobalTheory_Mem_LevPres_mem_levEnvJ
import Theorems.hex_90.hex_7c.Thm_GlobalTheory_Mem_LevPres_levEnv_chi
import Theorems.hex_c5.hex_4c.Thm_GlobalTheory_Mem_LevPres_levFn_datVt
import Theorems.hex_22.hex_58.Thm_GlobalTheory_Mem_LevPres_chr_eq_one
import Theorems.hex_fb.hex_4f.Thm_GlobalTheory_Mem_LevPres_prod_glue
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_32.hex_25.Thm_Formalism_L2_Col_detChar_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ff.hex_33.Thm_GlobalTheory_CharVal_MaxV_inv
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_7a.hex_13.Thm_GlobalTheory_KFormsCmp_Ext_inv
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_25.hex_42.Thm_GlobalTheory_Mem_R3_tup_ixOf
import Theorems.hex_59.hex_02.Thm_GlobalTheory_T_dBlk_eq_blkDet_coarse
import Theorems.hex_e9.hex_54.Thm_GlobalTheory_T_liftLevelCharacter_typePrime_eq_columnCharacter
import Theorems.hex_82.hex_08.Thm_GlobalTheory_T_liftResidueTwistCharacter_eq_resChar
import Theorems.hex_b7.hex_ec.Thm_GlobalTheory_T_mem_blockTri_blkOf_and_blk2_iff_mem_blockUT
import Theorems.hex_01.hex_51.Thm_GlobalTheory_T_typePrimes_disjoint_twistChosenPrimes
import Theorems.hex_cb.hex_83.Thm_GlobalTheory_T_upperLeftBlock_eq_one_iff_mem_HK
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevPres
open Formalism.L2.DIV
namespace GlobalTheory.Mem.LevPres
theorem _root_.solution : ∀ (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (U : Set I.ι)
    (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)), I.Ok → ValsIn I → LevOf X I U L →
    ∀ (i : Fin X.toD7.R.m) (t : TupU I U) (eG : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV ≃* Bridge.Gf (Vc X.toD7 i)),
    (∀ x, LiftBrg.castGL (LiftBrg.rkEq X i).symm (Formalism.UG.bc (swapAE X.toD7)
          ((eG x : Bridge.Gf (Vc X.toD7 i)) : GL (Fin (Vc X.toD7 i).rank) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af X.toD7.host.F ⊗[X.toD7.host.F] X.toD7.host.E))) =
        (x : GL (Fin X.B.R.nV) (LiftBrg.EA X))) →
    ∃ hJ : (levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).J =
        (Bridge.colJ X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t)
          (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.grp).map eG.toMonoidHom,
      ∀ (k : Bridge.colJ X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t) (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.grp)
        (hk : eG (k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) ∈ (levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).J),
        (((levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).χ ⟨eG k, hk⟩)⁻¹ : ℂˣ) =
          Units.map X.toD7.what₂.embLL.toMonoidHom ((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.chr
            (Formalism.L2.Col.redH X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t) _
              ((Bridge.colJEquiv X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t) _).symm k))) ∧
        ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) ∈ Bridge.principalCongruenceSubgroup X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t) →
          (levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).χ ⟨eG k, hk⟩ = 1) := by
  intro X px I U L hI hV hL i t eG heG
  classical
  have hβ : L.βV i = 1 := hL.beta.1 i
  have hPg : L.Pg = (X.B.primes px).vGs := hL.Pg
  have hQ : L.Q t = Formalism.L2.Col.QE I.sel t.1 := by rw [hL.Q t, ← tup_ixOf I t]
  have hdisj := GlobalTheory.T.typePrimes_disjoint_twistChosenPrimes X px I U L hI hV hL t
  have hrk := LiftBrg.rkEq X i
  have hnV : X.B.R.nV = X.B.R.r + X.B.R.t := rfl
  have hM : ∀ x : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV,
      Formalism.UG.bc (swapAE X.toD7) ((eG x : Bridge.Gf (Vc X.toD7 i)) : GL (Fin (Vc X.toD7 i).rank) _) =
        LiftBrg.castGL hrk (x : GL (Fin X.B.R.nV) (LiftBrg.EA X)) := by
    intro x
    rw [← heG x]
    exact (castGL_castGL_symm' _ _).symm
  have hUA : ∀ y : Bridge.Gf (Vc X.toD7 i),
      Formalism.UG.bc (swapAE X.toD7) (y : GL (Fin (Vc X.toD7 i).rank) _) ∈ UA X.toD7.sp.cm (Vc X.toD7 i).gram := by
    rintro ⟨_, g, rfl⟩
    exact GlobalTheory.LevSplit.finE_mem_UA _ g

  have hHv : ∀ (w : LiftBrg.sgL X I U t) (hw : w.1 ∈ (X.B.primes px).vGs) (g : GL (Fin X.B.R.nV) (𝓞 X.B.fields.E ⧸ w.1.asIdeal)),
      g ∈ ((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv w).H ↔ g ∈ Formalism.L2.Col.HK X.B.R.nV _ X.B.R.r [X.B.R.t] := by
    intro w hw g
    show g ∈ (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w).H ↔ _
    have e : Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w = Formalism.L2.Col.mtTyK I.Ch ((i : ℕ) + 1) ⟨w.1, hw⟩ :=
      Formalism.L2.Col.LevFam.glue_of_mem _ _ w hw
    rw [e]
    rfl
  have hHq : ∀ (w : LiftBrg.sgL X I U t) (hw : w.1 ∉ (X.B.primes px).vGs) (g : GL (Fin X.B.R.nV) (𝓞 X.B.fields.E ⧸ w.1.asIdeal)),
      g ∈ ((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv w).H ↔ g ∈ Formalism.L2.Col.blockUT X.B.R.nV _ X.B.R.r [X.B.R.t] := by
    intro w hw g
    show g ∈ (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w).H ↔ _
    have e : Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w =
        Formalism.L2.Col.mtTyQ X.B.R (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K) (Formalism.L2.Col.QE I.sel t.1)
          ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩ :=
      Formalism.L2.Col.LevFam.glue_of_not _ _ w hw
    rw [e]
    rfl

  have hmem : ∀ x : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV,
      eG x ∈ (levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).J ↔
        x ∈ Bridge.colJ X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t)
          (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.grp := by
    intro x
    have hx0 := hUA (eG x)
    rw [hM x] at hx0
    have hcr : ∀ PP : Pl X.toD7.host.E,
        LiftBrg.castGL hrk (redFn (1 : GL (Fin X.B.R.nV) (LiftBrg.EA X)) PP (x : GL (Fin X.B.R.nV) (LiftBrg.EA X))) =
          redFn (1 : GL (Fin (Vc X.toD7 i).rank) (LiftBrg.EA X)) PP
            (LiftBrg.castGL hrk (x : GL (Fin X.B.R.nV) (LiftBrg.EA X))) :=
      fun PP => (castGL_redFn hrk _ PP).symm
    rw [mem_levEnvJ, hM x, hβ, mem_lev, mem_parLev, castGL_St]
    refine Iff.trans ?_ (mem_colJ_iff X.toD7.sp.cm X.B.R.nV (LiftBrg.sgL X I U t) _ x).symm
    constructor
    · rintro ⟨⟨-, hSt, hg, hq⟩, hr⟩
      have hr' : rTup 1 (flag1L (L.datVt i t)) (LiftBrg.castGL hrk (x : GL (Fin X.B.R.nV) (LiftBrg.EA X))) = 1 :=
        Subgroup.mem_bot.1 hr
      have hx : (x : GL (Fin X.B.R.nV) (LiftBrg.EA X)) ∈ Formalism.L2.Col.J0 X.toD7.sp.cm X.B.R.nV ∅ :=
        (mem_J0_empty _ _ _).2 ⟨x.2, hSt⟩
      refine ⟨hx, (Subgroup.mem_pi _).2 fun w _ => ?_⟩
      show Formalism.L2.Col.redG X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t) ⟨_, hx⟩ w ∈
        ((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv w).H
      rw [show Formalism.L2.Col.redG X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t) ⟨_, hx⟩ w =
        redFn (1 : GL (Fin X.B.R.nV) (LiftBrg.EA X)) (w.1 : Pl X.toD7.host.E) (x : GL (Fin X.B.R.nV) (LiftBrg.EA X))
          from redG_apply' _ _ _ _ hx w]
      by_cases hw : w.1 ∈ (X.B.primes px).vGs
      · rw [hHv w hw]
        have hPP : w.1 ∈ (flag1L (L.datVt i t)).Pg := by
          show w.1 ∈ L.Pg
          rw [hPg]; exact hw
        have h1 : LiftBrg.castGL hrk (redFn (1 : GL (Fin X.B.R.nV) (LiftBrg.EA X)) (w.1 : Pl X.toD7.host.E)
            (x : GL (Fin X.B.R.nV) (LiftBrg.EA X))) ∈ blockTri (blkOf X.B.R.r X.B.R.t) := by
          convert hg w.1 hPP using 2
          all_goals first | rfl | exact hcr _
        rw [castGL_blkOf] at h1
        have h2 := ((GlobalTheory.T.mem_blockTri_blkOf_and_blk2_iff_mem_blockUT hnV _).1).1 h1
        refine (GlobalTheory.T.upperLeftBlock_eq_one_iff_mem_HK hnV (Formalism.L2.Col.r_le_nV X.B.R) _ h2).1 ?_
        have h3 : upperLeftBlock (flag1L (L.datVt i t)).hr (LiftBrg.castGL hrk (redFn (1 : GL (Fin X.B.R.nV) (LiftBrg.EA X))
            (w.1 : Pl X.toD7.host.E) (x : GL (Fin X.B.R.nV) (LiftBrg.EA X)))) = 1 := by
          have h3' : upperLeftBlock (flag1L (L.datVt i t)).hr (redFn (1 : GL (Fin (Vc X.toD7 i).rank) (LiftBrg.EA X)) (w.1 : Pl X.toD7.host.E)
              (LiftBrg.castGL hrk (x : GL (Fin X.B.R.nV) (LiftBrg.EA X)))) = 1 := congrFun hr' ⟨w.1, hPP⟩
          convert h3' using 2
          all_goals first | rfl | exact hcr _
        rw [generalLinearGroupCastOfEq_rowBlock_eq hrk (flag1L (L.datVt i t)).hr (Formalism.L2.Col.r_le_nV X.B.R)] at h3
        exact h3
      · rw [hHq w hw]
        have hq' : w.1 ∈ Formalism.L2.Col.QE I.sel t.1 := (Finset.mem_union.mp w.2).resolve_left hw
        have hPP : w.1 ∈ (flag1L (L.datVt i t)).Q := by
          show w.1 ∈ L.Q t
          rw [hQ]; exact hq'
        have h1 : LiftBrg.castGL hrk (redFn (1 : GL (Fin X.B.R.nV) (LiftBrg.EA X)) (w.1 : Pl X.toD7.host.E)
            (x : GL (Fin X.B.R.nV) (LiftBrg.EA X))) ∈ blockTri (blk2 X.B.R.r) := by
          convert hq w.1 hPP using 2
          all_goals first | rfl | exact hcr _
        rw [generalLinearGroupCastOfEq_mem_twoBlockTri_iff] at h1
        exact ((GlobalTheory.T.mem_blockTri_blkOf_and_blk2_iff_mem_blockUT hnV _).2).1 h1
    · rintro ⟨hx, hH⟩
      have hSt := ((mem_J0_empty _ _ _).1 hx).2
      have hw' : ∀ w : LiftBrg.sgL X I U t, redFn (1 : GL (Fin X.B.R.nV) (LiftBrg.EA X)) (w.1 : Pl X.toD7.host.E)
          (x : GL (Fin X.B.R.nV) (LiftBrg.EA X)) ∈ ((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv w).H := fun w => by
        rw [show redFn (1 : GL (Fin X.B.R.nV) (LiftBrg.EA X)) (w.1 : Pl X.toD7.host.E) (x : GL (Fin X.B.R.nV) (LiftBrg.EA X)) =
          Formalism.L2.Col.redG X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t) ⟨_, hx⟩ w from (redG_apply' _ _ _ _ hx w).symm]
        exact (Subgroup.mem_pi _).1 hH w (Set.mem_univ _)
      refine ⟨⟨hx0, hSt, fun PP hPP => ?_, fun PP hPP => ?_⟩, ?_⟩
      · have hv : PP ∈ (X.B.primes px).vGs := by rw [← hPg]; exact hPP
        have hk := (hHv ⟨PP, Finset.mem_union_left _ hv⟩ hv _).1 (hw' ⟨PP, Finset.mem_union_left _ hv⟩)
        rw [← hcr, castGL_blkOf]
        exact ((GlobalTheory.T.mem_blockTri_blkOf_and_blk2_iff_mem_blockUT hnV _).1).2 (Formalism.L2.Col.HK_le_blockUT _ _ _ _ hk)
      · have hq' : PP ∈ Formalism.L2.Col.QE I.sel t.1 := by rw [← hQ]; exact hPP
        have hb : redFn (1 : GL (Fin X.B.R.nV) (LiftBrg.EA X)) PP (x : GL (Fin X.B.R.nV) (LiftBrg.EA X)) ∈
            Formalism.L2.Col.blockUT X.B.R.nV _ X.B.R.r [X.B.R.t] := by
          by_cases hv : PP ∈ (X.B.primes px).vGs
          · exact Formalism.L2.Col.HK_le_blockUT _ _ _ _
              ((hHv ⟨PP, Finset.mem_union_right _ hq'⟩ hv _).1 (hw' ⟨PP, Finset.mem_union_right _ hq'⟩))
          · exact (hHq ⟨PP, Finset.mem_union_right _ hq'⟩ hv _).1 (hw' ⟨PP, Finset.mem_union_right _ hq'⟩)
        rw [← hcr, generalLinearGroupCastOfEq_mem_twoBlockTri_iff]
        exact ((GlobalTheory.T.mem_blockTri_blkOf_and_blk2_iff_mem_blockUT hnV _).2).2 hb
      · refine Subgroup.mem_bot.2 ?_
        funext PP
        have hv : PP.1 ∈ (X.B.primes px).vGs := by rw [← hPg]; exact PP.2
        have hk := (hHv ⟨PP.1, Finset.mem_union_left _ hv⟩ hv _).1 (hw' ⟨PP.1, Finset.mem_union_left _ hv⟩)
        show upperLeftBlock (L.datVt i t).hr (redFn 1 PP.1 (LiftBrg.castGL hrk (x : GL (Fin X.B.R.nV) (LiftBrg.EA X)))) = 1
        rw [← hcr, generalLinearGroupCastOfEq_rowBlock_eq hrk (L.datVt i t).hr (Formalism.L2.Col.r_le_nV X.B.R)]
        exact (GlobalTheory.T.upperLeftBlock_eq_one_iff_mem_HK hnV _ _ (Formalism.L2.Col.HK_le_blockUT _ _ _ _ hk)).2 hk

  have hJ : (levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).J =
      (Bridge.colJ X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t)
        (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.grp).map eG.toMonoidHom := by
    ext y
    rw [Subgroup.mem_map]
    constructor
    · intro hy
      refine ⟨eG.symm y, (hmem _).1 (by rwa [eG.apply_symm_apply]), eG.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).2 hx
  refine ⟨hJ, fun k hk => ?_⟩
  have hm1 := Bridge.colJEquiv_symm_coe X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t)
    (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.grp k
  have hxk : ((((Bridge.colJEquiv X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t)
      (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.grp).symm k : Formalism.L2.Col.JH _ _ _ _ _) :
        Formalism.L2.Col.J0 X.toD7.sp.cm X.B.R.nV ∅) : GL (Fin X.B.R.nV) (LiftBrg.EA X)) =
      ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) : GL (Fin X.B.R.nV) (LiftBrg.EA X)) := congrArg Subtype.val hm1
  have hredw : ∀ w : LiftBrg.sgL X I U t,
      ((Formalism.L2.Col.redH X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t) _
        ((Bridge.colJEquiv X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t)
          (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.grp).symm k) : _) : Formalism.L2.Col.GLG _ _ _) w =
        redFn (1 : GL (Fin X.B.R.nV) (LiftBrg.EA X)) (w.1 : Pl X.toD7.host.E)
          ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) : GL (Fin X.B.R.nV) (LiftBrg.EA X)) := by
    intro w
    exact (redH_apply' _ _ _ _ _ w).trans (congrArg _ hxk)
  have hcrk : ∀ PP : Pl X.toD7.host.E,
      redFn (1 : GL (Fin (Vc X.toD7 i).rank) (LiftBrg.EA X)) PP
          (LiftBrg.castGL hrk ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) : GL (Fin X.B.R.nV) (LiftBrg.EA X))) =
        LiftBrg.castGL hrk (redFn (1 : GL (Fin X.B.R.nV) (LiftBrg.EA X)) PP
          ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) : GL (Fin X.B.R.nV) (LiftBrg.EA X))) :=
    fun PP => castGL_redFn hrk _ PP
  have perw : ∀ (w : LiftBrg.sgL X I U t) (g : GL (Fin X.B.R.nV) (𝓞 X.B.fields.E ⧸ w.1.asIdeal))
      (hg : g ∈ ((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv w).H),
      g = redFn (1 : GL (Fin X.B.R.nV) (LiftBrg.EA X)) (w.1 : Pl X.toD7.host.E)
          ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) : GL (Fin X.B.R.nV) (LiftBrg.EA X)) →
      Units.map X.toD7.what₂.embLL.toMonoidHom (((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv w).lam ⟨g, hg⟩) =
        if (w.1 : Pl X.toD7.host.E) ∈ (X.B.primes px).vGs then
          L.chi ((i : ℕ) + 1) w.1 (dBlk (blkOf X.toD7.R.r X.toD7.R.t) 1 (redFn (1 : GL (Fin (Vc X.toD7 i).rank) (LiftBrg.EA X)) w.1
            (LiftBrg.castGL hrk ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) : GL (Fin X.B.R.nV) (LiftBrg.EA X)))))
        else (L.xiR t w.1 (dBlk (blk2 X.toD7.R.r) 1 (redFn (1 : GL (Fin (Vc X.toD7 i).rank) (LiftBrg.EA X)) w.1
            (LiftBrg.castGL hrk ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) : GL (Fin X.B.R.nV) (LiftBrg.EA X))))))⁻¹ := by
    intro w g hg hgw
    by_cases hv : (w.1 : Pl X.toD7.host.E) ∈ (X.B.primes px).vGs
    · rw [if_pos hv]
      have hg' : g ∈ Formalism.L2.Col.HK X.B.R.nV _ X.B.R.r [X.B.R.t] := (hHv w hv g).1 hg
      have hb := Formalism.L2.Col.HK_le_blockUT _ _ _ _ hg'
      have e : Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w = Formalism.L2.Col.mtTyK I.Ch ((i : ℕ) + 1) ⟨w.1, hv⟩ :=
        Formalism.L2.Col.LevFam.glue_of_mem _ _ w hv
      have l1 : ((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv w).lam ⟨g, hg⟩ =
          ((Formalism.L2.Col.mtTyK I.Ch ((i : ℕ) + 1) ⟨w.1, hv⟩).lam ⟨g, hg'⟩)⁻¹ := by
        show ((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w).lam⁻¹) ⟨g, hg⟩ = _
        rw [MonoidHom.inv_apply, lev_eq_of_eq e g hg hg']
      have l2 : (Formalism.L2.Col.mtTyK I.Ch ((i : ℕ) + 1) ⟨w.1, hv⟩).lam ⟨g, hg'⟩ =
          (Formalism.L2.Col.chiAt I.Ch ⟨w.1, hv⟩ (i : ℕ))⁻¹
            (Formalism.L2.Col.blkDet X.B.R.nV _ (Formalism.L2.Col.coarse X.B.R.r [X.B.R.t]) 1 ⟨g, hb⟩) := by
        show Formalism.L2.Col.lamKV (Formalism.L2.Col.chiAt I.Ch ⟨w.1, hv⟩ ((i : ℕ) + 1 - 1)) X.B.R.nV X.B.R.r X.B.R.t ⟨g, hg'⟩ = _
        rw [Nat.add_sub_cancel]
        unfold Formalism.L2.Col.lamKV Formalism.L2.Col.lamK
        rw [MonoidHom.comp_apply, Formalism.L2.Col.detChar_apply]
        simp only [List.length_singleton, Finset.prod_range_one]
        rfl
      have d1 : dBlk (blkOf X.B.R.r X.B.R.t) 1 g =
          Formalism.L2.Col.blkDet X.B.R.nV _ (Formalism.L2.Col.coarse X.B.R.r [X.B.R.t]) 1 ⟨g, hb⟩ := (GlobalTheory.T.dBlk_eq_blkDet_coarse hnV g hb).1
      have d2 : dBlk (blkOf X.toD7.R.r X.toD7.R.t) 1 (redFn (1 : GL (Fin (Vc X.toD7 i).rank) (LiftBrg.EA X)) w.1
            (LiftBrg.castGL hrk ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) : GL (Fin X.B.R.nV) (LiftBrg.EA X)))) =
          dBlk (blkOf X.B.R.r X.B.R.t) 1 g :=
        (congrArg _ (hcrk w.1)).trans ((generalLinearGroupCastOfEq_diagBlock_eq hrk _ _ _).trans (congrArg _ hgw.symm))
      rw [l1, l2, MonoidHom.inv_apply, inv_inv]
      refine (GlobalTheory.T.liftLevelCharacter_typePrime_eq_columnCharacter X px I U L hI hL i ⟨w.1, hv⟩ _).symm.trans ?_
      exact congrArg _ (d2.trans d1).symm

    · rw [if_neg hv]
      have hq' : (w.1 : Pl X.toD7.host.E) ∈ Formalism.L2.Col.QE I.sel t.1 := (Finset.mem_union.mp w.2).resolve_left hv
      have hb : g ∈ Formalism.L2.Col.blockUT X.B.R.nV _ X.B.R.r [X.B.R.t] := (hHq w hv g).1 hg
      have e : Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w =
          Formalism.L2.Col.mtTyQ X.B.R (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K) (Formalism.L2.Col.QE I.sel t.1)
            ⟨w.1, hq'⟩ := Formalism.L2.Col.LevFam.glue_of_not _ _ w hv
      have l1 : ((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv w).lam ⟨g, hg⟩ =
          ((Formalism.L2.Col.mtTyQ X.B.R (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K) (Formalism.L2.Col.QE I.sel t.1)
            ⟨w.1, hq'⟩).lam ⟨g, hb⟩)⁻¹ := by
        show ((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w).lam⁻¹) ⟨g, hg⟩ = _
        rw [MonoidHom.inv_apply, lev_eq_of_eq e g hg hb]
      have l2 : (Formalism.L2.Col.mtTyQ X.B.R (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K) (Formalism.L2.Col.QE I.sel t.1)
            ⟨w.1, hq'⟩).lam ⟨g, hb⟩ =
          Formalism.L2.DIV.resChar (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K) w.1
            (Formalism.L2.Col.blkDet X.B.R.nV _ (Formalism.L2.Col.coarse X.B.R.r [X.B.R.t]) 1 ⟨g, hb⟩) := by
        show Formalism.L2.Col.lamQP (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K) w.1 X.B.R.nV X.B.R.r X.B.R.t ⟨g, hb⟩ = _
        unfold Formalism.L2.Col.lamQP Formalism.L2.Col.lamQ
        rw [Formalism.L2.Col.detChar_apply]
        simp only [List.length_singleton, Finset.prod_range_one]
      have d1 : dBlk (blk2 X.B.R.r) 1 g =
          Formalism.L2.Col.blkDet X.B.R.nV _ (Formalism.L2.Col.coarse X.B.R.r [X.B.R.t]) 1 ⟨g, hb⟩ := (GlobalTheory.T.dBlk_eq_blkDet_coarse hnV g hb).2
      have d2 : dBlk (blk2 X.toD7.R.r) 1 (redFn (1 : GL (Fin (Vc X.toD7 i).rank) (LiftBrg.EA X)) w.1
            (LiftBrg.castGL hrk ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) : GL (Fin X.B.R.nV) (LiftBrg.EA X)))) =
          dBlk (blk2 X.B.R.r) 1 g :=
        (congrArg _ (hcrk w.1)).trans ((generalLinearGroupCastOfEq_twoBlock_diagBlock_eq hrk _ _).trans (congrArg _ hgw.symm))
      rw [l1, l2]
      refine (map_inv (Units.map X.toD7.what₂.embLL.toMonoidHom) _).trans ?_
      congr 1
      refine (GlobalTheory.T.liftResidueTwistCharacter_eq_resChar X px I U L hI hV hL t w.1 hq' _).symm.trans ?_
      exact congrArg _ (d2.trans d1).symm

  obtain ⟨φ, hφ⟩ : ∃ φ : Pl X.toD7.host.E → ℂˣ, ∀ PP, φ PP =
      if PP ∈ (X.B.primes px).vGs then
        L.chi ((i : ℕ) + 1) PP (dBlk (blkOf X.toD7.R.r X.toD7.R.t) 1 (redFn (1 : GL (Fin (Vc X.toD7 i).rank) (LiftBrg.EA X)) PP
          (LiftBrg.castGL hrk ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) : GL (Fin X.B.R.nV) (LiftBrg.EA X)))))
      else (L.xiR t PP (dBlk (blk2 X.toD7.R.r) 1 (redFn (1 : GL (Fin (Vc X.toD7 i).rank) (LiftBrg.EA X)) PP
          (LiftBrg.castGL hrk ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) : GL (Fin X.B.R.nV) (LiftBrg.EA X))))))⁻¹ :=
    ⟨_, fun _ => rfl⟩
  have e1 : (levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).χ ⟨eG k, hk⟩ =
      levFn 1 (flag1L (L.datVt i t))
        (LiftBrg.castGL hrk ((k : Formalism.L2.Col.UAd X.toD7.sp.cm X.B.R.nV) : GL (Fin X.B.R.nV) (LiftBrg.EA X))) := by
    refine (levEnv_chi _ _ _ _ hk).trans ?_
    rw [hM k, hβ]
  have hch : (((levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).χ ⟨eG k, hk⟩)⁻¹ : ℂˣ) =
      Units.map X.toD7.what₂.embLL.toMonoidHom ((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.chr
        (Formalism.L2.Col.redH X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t) _
          ((Bridge.colJEquiv X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t)
            (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.grp).symm k))) := by
    refine (congrArg (·⁻¹) e1).trans ?_
    refine Eq.trans ?_ (congrArg (Units.map X.toD7.what₂.embLL.toMonoidHom)
      (Formalism.L2.Col.LevFam.chr_apply (X := X.B.fields) (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv _).symm)
    refine Eq.trans ?_ (map_prod _ _ _).symm
    refine Eq.trans ?_ (Finset.prod_congr rfl fun w _ => ((perw w _ _ (hredw w)).trans (hφ w.1).symm).symm)
    refine (congrArg (·⁻¹) (levFn_datVt X L i t _)).trans ?_
    refine prod_glue (E := X.toD7.host.E) L.Pg (L.Q t) _ _ hPg hQ hdisj _ _ φ (fun PP hP => ?_) (fun PP hP => ?_)
    · exact (hφ PP).trans ((if_pos hP).trans (inv_inv _).symm)
    · exact (hφ PP).trans (if_neg (Finset.disjoint_right.1 hdisj hP))
  refine ⟨hch, fun hk1 => ?_⟩
  have hred1 := (Bridge.mem_principal_congruence_iff X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t)
    (((Bridge.colJEquiv X.toD7.sp.cm X.B.R.nV ∅ (LiftBrg.sgL X I U t)
      (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.grp).symm k : Formalism.L2.Col.JH _ _ _ _ _) :
        Formalism.L2.Col.J0 X.toD7.sp.cm X.B.R.nV ∅)).1 (by rw [hm1]; exact hk1)
  refine inv_eq_one.mp (hch.trans ?_)
  refine (congrArg (Units.map X.toD7.what₂.embLL.toMonoidHom)
    (chr_eq_one (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv _ hred1)).trans ?_
  exact map_one _
end GlobalTheory.Mem.LevPres
