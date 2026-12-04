-- Prove2me | Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:17:36.382471+00:00
-- url     : https://prove2.me/theorems/85ad01e5-81b0-5ab7-81dc-97c98443e2b0
-- title:
--   Unitary Conjugation
-- statement:
--   Definitions and structural lemmas for Unitary Conjugation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/UnitaryConjugation.lean

import Mathlib
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_9f.hex_3a.Thm_GlobalTheory_RecDict_exists_isDetRoot
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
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
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.WeilM
open GlobalTheory.Mem.Th (IsCuspForm)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ComplexConjugate
namespace GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def flatDet (ξ : (AE D)ˣ →* Circle) (V : HSp D) (g : GA D V) : ℂ := ξ (GlobalTheory.RecDict.exists_isDetRoot D V g).choose
abbrev UB {n : ℕ} (J : Matrix (Fin n) (Fin n) D.host.E) : Type := WeilTensorModels.UA D.sp.cm.sig J
abbrev incM {m n : Type} (J : Matrix m n D.host.E) : Matrix m n (AE D) := WeilTensorModels.incM D.host.F J
theorem mt_gram (V : HSp D) (g : GA D V) : ((mt V g).map (cA D))ᵀ * incM V.gram * mt V g = incM V.gram := g.2
theorem incM_smul {m n : Type} (c : D.host.E) (J : Matrix m n D.host.E) : incM (c • J) = incA D c • incM J := by
  ext a b
  simp only [incM, WeilTensorModels.incM, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
def conjU (V : HSp D) {J : Matrix (Fin V.rank) (Fin V.rank) D.host.E} (c : D.host.E) (h : J = c • V.gram) (g : GA D V) :
    UB J :=
  ⟨GeneralLinearGroup.map (cA D) (matHom V g), by
    have e : ((mt V g).map (cA D)).map (cA D) = mt V g := Matrix.ext fun _ _ => Formalism.L2.Theta.cA_cA _
    show ((mt V g).map (cA D))ᵀ * incM J * ((mt V g).map (cA D)).map (cA D) = incM J
    rw [e, h, incM_smul, Matrix.mul_smul, Matrix.smul_mul, mt_gram]⟩
def blk {R : Type} [Zero R] {p q d : ℕ} (e : Fin p ⊕ Fin q ≃ Fin d) (A : Matrix (Fin p) (Fin p) R)
    (B : Matrix (Fin q) (Fin q) R) : Matrix (Fin d) (Fin d) R := reindex e e (fromBlocks A 0 0 B)
theorem blk_mul {R : Type} [CommRing R] {p q d : ℕ} (e : Fin p ⊕ Fin q ≃ Fin d) (A A' : Matrix (Fin p) (Fin p) R)
    (B B' : Matrix (Fin q) (Fin q) R) : blk e A B * blk e A' B' = blk e (A * A') (B * B') := by
  simp only [blk, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add]
theorem blk_one {R : Type} [CommRing R] {p q d : ℕ} (e : Fin p ⊕ Fin q ≃ Fin d) :
    blk e (1 : Matrix (Fin p) (Fin p) R) 1 = 1 := by
  simp only [blk, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
theorem blk_map {R R' : Type} [Zero R] [Zero R'] {p q d : ℕ} (e : Fin p ⊕ Fin q ≃ Fin d) (A : Matrix (Fin p) (Fin p) R)
    (B : Matrix (Fin q) (Fin q) R) {f : R → R'} (h : f 0 = 0) : (blk e A B).map f = blk e (A.map f) (B.map f) := by
  unfold blk
  rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map]
  simp only [Matrix.map_zero _ h]
theorem blk_transpose {R : Type} [Zero R] {p q d : ℕ} (e : Fin p ⊕ Fin q ≃ Fin d) (A : Matrix (Fin p) (Fin p) R)
    (B : Matrix (Fin q) (Fin q) R) : (blk e A B)ᵀ = blk e Aᵀ Bᵀ := by
  simp only [blk, Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose, Matrix.transpose_zero]
def skewGram (A B : HSp D) {d : ℕ} (e : Fin A.rank ⊕ Fin B.rank ≃ Fin d) : Matrix (Fin d) (Fin d) D.host.E :=
  D.host.xi0 • blk e A.gramᵀ B.gramᵀ
def blkU (A B : HSp D) {d : ℕ} (e : Fin A.rank ⊕ Fin B.rank ≃ Fin d) {J : Matrix (Fin d) (Fin d) D.host.E}
    (h : J = skewGram A B e) (x : GA D A × GA D B) : UB J :=
  ⟨⟨blk e (mt A x.1) (mt B x.2), blk e (mt A x.1⁻¹) (mt B x.2⁻¹),
    by simp only [Formalism.L2.Theta.mt, blk_mul, map_inv, Units.mul_inv, blk_one],
    by simp only [Formalism.L2.Theta.mt, blk_mul, map_inv, Units.inv_mul, blk_one]⟩, by
    have k : ∀ (V : HSp D) (g : GA D V), (mt V g)ᵀ * incM V.gramᵀ * (mt V g).map (cA D) = incM V.gramᵀ := fun V g => by
      have := congrArg transpose (mt_gram V g)
      rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at this
      exact this
    have e1 : incM (blk e A.gramᵀ B.gramᵀ) = blk e (incM A.gramᵀ) (incM B.gramᵀ) := blk_map _ _ _ (map_zero _)
    show (blk e (mt A x.1) (mt B x.2))ᵀ * incM J * (blk e (mt A x.1) (mt B x.2)).map (cA D) = incM J
    rw [h, skewGram, incM_smul, Matrix.mul_smul, Matrix.smul_mul, e1, blk_map _ _ _ (map_zero _), blk_transpose, blk_mul,
      blk_mul, k, k]⟩
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
def routeA (t : T) (i j : ℕ) : Path T (.grid i (j + 1)) (.grid (i + 1) j) :=
  .snoc (.down t (i + 1) j) (.one (.right i (j + 1)))
def routeB (t : T) (i j : ℕ) : Path T (.grid i (j + 1)) (.grid (i + 1) j) :=
  .snoc (.right i j) (.one (.down t i j))
variable (W : G.Weil) (M : Vol G)
def alg (a : Arrow T) : Submodule ℂ (Sch G a) :=
  Submodule.span ℂ {φ | ∃ f P, IsThetaFunO W.ψ (G.pS a.pair) (G.pT a.pair) f ∧
    (∀ τ, IsFockVacAt (heisO W.ψ (G.pS a.pair) (G.pT a.pair)) W.θ τ
      (cplxO (G.cartS W.cart a.pair τ) (G.onT W.cart a.pair τ)) f) ∧ φ = W.fock a.pair f P}
def IsAlg {X Y : Node} {p : Path T X Y} (τ : TotT G p) : Prop :=
  ∀ d ∈ τ.support, Path.Fam.All (fun a f => f ∈ alg W a) d
variable (t : T) (i j : ℕ)
variable (G) in

abbrev spV : HSp D := G.V (.grid i (j + 1))
variable (G) in

abbrev spW : HSp D := G.V (.grid (i + 1) (j + 1))
variable (G) in

abbrev spW₁ : HSp D := G.V (.grid i j)
variable (G) in

abbrev spV₁ : HSp D := G.V (.grid (i + 1) j)
variable (G) in

def eps : ℕ := (spW₁ G i j).rank % 2
variable (G) in

def alpha : (AE D)ˣ →* Circle := L.mu t (j + 1) * L.eta ^ eps G i j
variable (G) in

def beta : (AE D)ˣ →* Circle := G.ch.chi (D.R.m - i) * L.eta ^ eps G i j
variable (G) in

def xiV (g : GA D (spV G i j)) : ℂ := flatDet (L.eta ^ (2 * eps G i j))⁻¹ _ g
variable (G) in

def xiV₁ (g : GA D (spV₁ G i j)) : ℂ := flatDet (L.mu t (j + 1) * G.ch.chi (D.R.m - i))⁻¹ _ g
structure LiftsCusp (F : Fn G (.grid i (j + 1))) : Prop where

  x : ∀ f ∈ alg W (.right i (j + 1)), IsCuspForm W.θ (spW G i j) (liftA W M (.right i (j + 1)) f F)

  th : ∀ f ∈ alg W (.down t i j), IsCuspForm W.θ (spW₁ G i j) (liftA W M (.down t i j) f F)

  thx : ∀ f ∈ alg W (.right i (j + 1)), ∀ f' ∈ alg W (.down t (i + 1) j),
    IsCuspForm W.θ (spV₁ G i j) (liftA W M (.down t (i + 1) j) f' (liftA W M (.right i (j + 1)) f F))

  xth : ∀ f ∈ alg W (.down t i j), ∀ f' ∈ alg W (.right i j),
    IsCuspForm W.θ (spV₁ G i j) (liftA W M (.right i j) f' (liftA W M (.down t i j) f F))
variable (G) in

abbrev Num : Type := Fin (spV G i j).rank ⊕ Fin (spV₁ G i j).rank ≃ Fin ((spW G i j).rank + (spW₁ G i j).rank)
variable (G) in

abbrev Geo : Type := WeilTensorModels.Geo D.sp.cm.sig (spW G i j).rank (spW₁ G i j).rank
structure IsTripleOf (e : Num G i j) (B : WeilTensorModels.Base D.host.F D.host.E) (Γ : Geo G i j)
    (X : WeilTensorModels.Chars D.host.F D.host.E) : Prop where

  ψ : B.ψ = W.ψ

  JW : Γ.V.J = (1 : D.host.E) • (spW G i j).gram

  JW₁ : Γ.V'.J = (-1 : D.host.E) • (spW₁ G i j).gram

  JWW : Γ.W.J = skewGram (spV G i j) (spV₁ G i j) e

  cart : ∀ w, ∃ τ, (∀ x, (B.emb w).1 x = conj (tauE D τ x)) ∧ Γ.V.θ w = W.cart (.grid (i + 1) (j + 1)) τ ∧
    Γ.V'.θ w = -W.cart (.grid i j) τ ∧
    Γ.W.θ w = (blk e (W.cart (.grid i (j + 1)) τ) (W.cart (.grid (i + 1) j) τ)).map conj

  α : X.α = alpha G t i j

  β : X.β = beta G i j

  μW : Γ.M.μ = (M.ν (.grid (i + 1) (j + 1))).map (conjU _ 1 JW)

  μW₁ : Γ.M'.μ = (M.ν (.grid i j)).map (conjU _ (-1) JW₁)
variable {i j}
def mulG (S : HSp D) {n : ℕ} (x : Matrix (Fin n) (Fin S.rank) (AE D)) : Matrix (Fin n) (Fin S.rank) (AE D) :=
  HMul.hMul x (incM S.gram)
def colV {n : ℕ} (e : Num G i j) (u : Matrix (Fin n) (Fin ((spW G i j).rank + (spW₁ G i j).rank)) (AE D)) :
    Matrix (Fin n) (Fin (spV G i j).rank) (AE D) := u.submatrix id fun k => e (.inl k)
def adjV₁ {n : ℕ} (e : Num G i j) (u : Matrix (Fin n) (Fin ((spW G i j).rank + (spW₁ G i j).rank)) (AE D)) :
    Matrix (Fin n) (Fin (spV₁ G i j).rank) (AE D) :=
  -mulG (spV₁ G i j) ((u.submatrix id fun k => e (.inr k)).map (cA D))
variable {t}
def boxA (e : Num G i j) (d : PureT G (routeA t i j))
    (u : Matrix (Fin (spW G i j).rank) (Fin ((spW G i j).rank + (spW₁ G i j).rank)) (AE D)) : ℂ :=
  (d.1.2 : Sch G (.right i (j + 1))) (mulG (negSp (spW G i j)) (colV e u)ᵀ) *
    (d.2 : Sch G (.down t (i + 1) j)) (adjV₁ e u)
def boxB (e : Num G i j) (d : PureT G (routeB t i j))
    (u : Matrix (Fin (spW₁ G i j).rank) (Fin ((spW G i j).rank + (spW₁ G i j).rank)) (AE D)) : ℂ :=
  (d.1.2 : Sch G (.down t i j)) (mulG (spW₁ G i j) (colV e u)ᵀ) * (d.2 : Sch G (.right i j)) (adjV₁ e u)
def IsDatumA (e : Num G i j) (Γ : Geo G i j) (τ : TotT G (routeA t i j))
    (Φ : (Fin (spW G i j).rank × Fin ((spW G i j).rank + (spW₁ G i j).rank) → AF D.host.F) → ℂ) : Prop :=
  Φ ∈ schA D.host.F _ ∧ ∀ u, thetaSum D.host.F (Γ.M.co.rho W.ψ u Φ) = τ.sum fun d c => c * boxA e d u
def IsDatumB (e : Num G i j) (Γ : Geo G i j) (τ : TotT G (routeB t i j))
    (Φ : (Fin (spW₁ G i j).rank × Fin ((spW G i j).rank + (spW₁ G i j).rank) → AF D.host.F) → ℂ) : Prop :=
  Φ ∈ schA D.host.F _ ∧ ∀ u, thetaSum D.host.F (Γ.M'.co.rho W.ψ u Φ) = τ.sum fun d c => c * boxB e d u
variable (i j) in

def quotMeas : Measure (GA D (spV G i j) × GA D (spV₁ G i j)) :=
  ((M.ν (.grid i (j + 1))).restrict (M.fd (.grid i (j + 1)))).prod ((M.ν (.grid (i + 1) j)).restrict (M.fd (.grid (i + 1) j)))
variable (t) in

def ppInt (F : Fn G (.grid i (j + 1))) (F₁ : Fn G (.grid (i + 1) j)) (f : GA D (spV G i j) × GA D (spV₁ G i j) → ℂ)
    (x : GA D (spV G i j) × GA D (spV₁ G i j)) : ℂ :=
  f x * (xiV G i j x.1 * F x.1) * conj (conj (xiV₁ G t i j x.2) * F₁ x.2)
variable (t) in

def PairEq (F : Fn G (.grid i (j + 1))) (F₁ φ : Fn G (.grid (i + 1) j)) (f : GA D (spV G i j) × GA D (spV₁ G i j) → ℂ) :
    Prop :=
  IntegrableOn (fun g => φ g * conj (F₁ g)) (M.fd (.grid (i + 1) j)) (M.ν (.grid (i + 1) j)) ∧
    Integrable (ppInt t F F₁ f) (quotMeas M i j) ∧
    ∫ g in M.fd (.grid (i + 1) j), φ g * conj (F₁ g) ∂M.ν (.grid (i + 1) j) = ∫ x, ppInt t F F₁ f x ∂quotMeas M i j
def SquareFubini : Prop :=
  ∀ (D : D7) (T : Type) (L : LevCh D T) (μ0 : T) (sc : Consts) (G : GridData L sc) (W : G.Weil) (M : Vol G) (t : T) (i j : ℕ),
    L.Is μ0 → M.Is t → i + 1 ≤ D.R.m → j + 1 ≤ D.R.m →
    ∀ (e : Num G i j) B (Γ : Geo G i j) X om om', ∀ h : IsTripleOf W M t i j e B Γ X, WeilTensorModels.IsTriple B Γ X om om' →
    ∀ F F₁, IsCuspForm W.θ (spV G i j) F → IsCuspForm W.θ (spV₁ G i j) F₁ →
      (∀ τ Φ, IsAlg W τ → IsDatumA W e Γ τ Φ → TotConv W M (routeA t i j) τ F ∧ Γ.M.Conv om Φ ∧
        PairEq M t F F₁ (liftT W M (routeA t i j) τ F) fun x => Γ.M.I om Φ (blkU _ _ e h.JWW x)) ∧
      ∀ τ Φ, IsAlg W τ → IsDatumB W e Γ τ Φ → Φ ∈ Γ.M'.So B.ψ B.τ₁ →
        (τ.support.card ≤ 1 → TotConv W M (routeB t i j) τ F) ∧ Γ.M'.Conv om' Φ ∧
        (TotConv W M (routeB t i j) τ F →
          PairEq M t F F₁ (liftT W M (routeB t i j) τ F) fun x => Γ.M'.I om' Φ (blkU _ _ e h.JWW x))
def SquareCommutes : Prop :=
  ∀ (D : D7) (T : Type) (L : LevCh D T) (μ0 : T) (sc : Consts) (G : GridData L sc) (W : G.Weil) (M : Vol G) (t : T) (i j : ℕ),
    L.Is μ0 → M.Is t → i + 1 ≤ D.R.m → j + 1 ≤ D.R.m →
    ∀ (e : Num G i j) B (Γ : Geo G i j) X om om' R Rf, IsTripleOf W M t i j e B Γ X → WeilTensorModels.IsMatched B Γ X om om' R Rf →
    ∀ c, WeilTensorModels.IsConst B Γ X om om' R Rf c →
    ∀ τA τB ΦA ΦB, IsAlg W τA → IsAlg W τB → IsDatumA W e Γ τA ΦA → IsDatumB W e Γ τB ΦB →
      WeilTensorModels.PolMatch B Γ X R Rf ΦA ΦB →
    ∀ F, IsCuspForm W.θ (spV G i j) F → LiftsCusp W M t i j F →
      TotConv W M (routeA t i j) τA F ∧ TotConv W M (routeB t i j) τB F ∧
        liftT W M (routeA t i j) τA F = c • liftT W M (routeB t i j) τB F
def TwoRoutes : Prop := SquareFubini ∧ SquareCommutes
example (f : Sch G (.right i (j + 1))) (f' : Sch G (.down t (i + 1) j)) (F : Fn G (.grid i (j + 1))) :
    liftP W M (routeA t i j) (((), f), f') F = liftA W M (.down t (i + 1) j) f' (liftA W M (.right i (j + 1)) f F) := rfl
example : alpha G t i j / beta G i j = G.nu t i (j + 1) := mul_div_mul_right_eq_div _ _ _
end GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation
end


