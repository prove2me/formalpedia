-- Prove2me | Definitions.hex_e5.hex_39.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalVolumeLift
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalVolumeLift
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:48:24.469614+00:00
-- url     : https://prove2.me/theorems/e53996bf-861d-5314-b2b5-5ac1aa9335f3
-- title:
--   Spherical Volume Lift
-- statement:
--   Definitions and structural lemmas for Spherical Volume Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SphericalVolumeLift.lean

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_71.hex_e1.Thm_GlobalTheory_Cusp_two_mul_wittIndex_le
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_e6.hex_2e.Thm_GlobalTheory_Doubling_gram_hdbl
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_4c.hex_5a.Thm_GlobalTheory_Eis_EisValueAt_rTr
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift
open scoped ComplexConjugate InnerProductSpace Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.AutMult GlobalTheory.Cont
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
abbrev FinPl (D : D7) : Type := HeightOneSpectrum (𝓞 D.host.F)
abbrev RealMat (V : HSp D) : Type := D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ
abbrev Lat (V : HSp D) : Type := Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)
section Vectors
variable (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : RealMat S) (sT : RealMat T)
def IsFockVec (Φ : WO S T → ℂ) : Prop :=
  IsThetaFunO ψ S T Φ ∧ ∃ N : ℕ, ∀ l : List (D.what₂.Tau × Matrix (Fin T.rank) (Fin S.rank) ℂ), l.length = N →
    l.foldr (fun p f => annih (heisO ψ S T) θ p.1 (cplxO (sS p.1) (sT p.1)) p.2 f) Φ = 0
def IsSphOff (LS : Lat S) (LT : Lat T) (Sf : Finset (FinPl D)) (Φ : WO S T → ℂ) : Prop :=
  IsLatVac (heisO ψ S T) (latO S T LS LT fun v => v ∉ Sf) Φ
def IsCoef {X : Type} (x : X → WO S T → ℂ) (Φ : WO S T → ℂ) (c : X → ℂ) : Prop :=
  ∃ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 ∧
    ∀ p, c p = ∫ w in 𝓕, x p w * conj (Φ w) ∂μ
end Vectors
section Kernel
variable (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (A B : HSp D) (χA χB : (AE D)ˣ →* Circle)
  (sA : RealMat A) (sB : RealMat B)
def IsKernelPair (o : Bool) (P : (WO B A → ℂ) → Prop) (Q : (WO A B → ℂ) → Prop) (K₁ K₂ : GA D A → GA D B → ℂ)
    (c : GA D A → ℂ) : Prop :=
  match o with
  | true => ∃ (om : GA D B × GA D A →* Module.End ℂ (WO B A → ℂ)) (Φ₁ Φ₂ : WO B A → ℂ),
      IsWeilDatumO ψ B A χB χA om ∧ IsFockVec ψ θ B A sB sA Φ₁ ∧ IsFockVec ψ θ B A sB sA Φ₂ ∧ P Φ₁ ∧ P Φ₂ ∧
      (∀ g h, K₁ g h = thetaKO om h g Φ₁) ∧ (∀ g h, K₂ g h = thetaKO om h g Φ₂) ∧
      IsCoef B A (fun g : GA D A => om (1, g) Φ₁) Φ₂ c
  | false => ∃ (om : GA D A × GA D B →* Module.End ℂ (WO A B → ℂ)) (Φ₁ Φ₂ : WO A B → ℂ),
      IsWeilDatumO ψ A B χA χB om ∧ IsFockVec ψ θ A B sA sB Φ₁ ∧ IsFockVec ψ θ A B sA sB Φ₂ ∧ Q Φ₁ ∧ Q Φ₂ ∧
      (∀ g h, K₁ g h = conj (thetaKO om g h Φ₁)) ∧ (∀ g h, K₂ g h = conj (thetaKO om g h Φ₂)) ∧
      IsCoef A B (fun g : GA D A => om (g, 1) Φ₁) Φ₂ fun g => conj (c g)
variable {A B}
def lift (m : Measure (GA D A)) (K : GA D A → GA D B → ℂ) (f : GA D A → ℂ) : GA D B → ℂ :=
  fun h => petersson A m (fun g => K g h) f
def LiftConv (m : Measure (GA D A)) (ν : Measure (GA D B)) (K : GA D A → GA D B → ℂ) (f : GA D A → ℂ) : Prop :=
  (∀ h, Integrable (AutomorphicL2Unitary.descend (GQ A) fun g => K g h * conj (f g)) (autMeasure A m)) ∧ MemL2Quotient (GQ B) ν (lift m K f)
variable (B) in

def volQ (ν : Measure (GA D B)) : ℝ := (autMeasure B ν).real Set.univ
variable (A B) in

def HidaSetting (t : ℕ) (cA : CptF A) : Prop :=
  1 ≤ A.rank ∧ 1 ≤ t ∧ B.rank = A.rank + t ∧ IsInfFam θ ∧ HSpace.SigOK A ∧ IsCartanFrame A cA ∧
    (∀ τ, IsCartanInv (gramAt D A τ) (sA τ)) ∧ (∀ τ, IsCartanInv (gramAt D B τ) (sB τ)) ∧
    ∀ τ, cA τ * sA τ = Formalism.UG.Jpq (A.sig (tauE D τ)).1 (A.sig (tauE D τ)).2 * cA τ
end Kernel
def Convergent (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (A B : HSp D) (χA χB : (AE D)ˣ →* Circle) (sA : RealMat A)
    (sB : RealMat B) (t : ℕ) (cA : CptF A) (o : Bool) (K₁ K₂ : GA D A → GA D B → ℂ) (c : GA D A → ℂ)
    (m : Measure (GA D A)) (ν : Measure (GA D B)) (f₁ f₂ : GA D A → ℂ),
    HidaSetting θ A B sA sB t cA → (wittIndex B = 0 ∨ wittIndex B < t) → A.rank < t →
    IsKernelPair ψ θ A B χA χB sA sB o (fun _ => True) (fun _ => True) K₁ K₂ c →
    m.IsHaarMeasure → ν.IsHaarMeasure → f₁ ∈ A0 θ A cA → f₂ ∈ A0 θ A cA →
    LiftConv m ν K₁ f₁ ∧ LiftConv m ν K₂ f₂ ∧
      Integrable (fun g => c g * conj (petersson A m (rTr A g f₁) f₂)) m ∧
      petersson B ν (lift m K₁ f₁) (lift m K₂ f₂) = volQ B ν * ∫ g, c g * conj (petersson A m (rTr A g f₁) f₂) ∂m
section Local
variable (A : HSp D) (L : Lat A) (a : GL (Fin A.rank) (AE D))
def hgtW (w : InfinitePlace D.host.F) (g : Gw A w) : ℝ :=
  Doubling.hgtArch D.sp.cm.sig (Doubling.dblSp A).gram w (Formalism.UG.bc (compInf _ _ w) a)
    (Doubling.ioH _ D.sp.cm.sig (Doubling.gram_hdbl A) (g, 1))
def hgtV (v : FinPl D) (g : Gv A v) : ℝ :=
  Doubling.hgtFin D.sp.cm.sig (Doubling.dblSp A).gram L v (Doubling.ioH _ D.sp.cm.sig (Doubling.gram_hdbl A) (g, 1))
variable {Hs : Formalism.MainNotions.SchurIrreducible.Pl D.host.F → Type} [∀ v, NormedAddCommGroup (Hs v)] [∀ v, InnerProductSpace ℂ (Hs v)]
  (δ : ∀ v, GPl D.sp.cm.sig A.gram v →* (Hs v →L[ℂ] Hs v)) (x y : ∀ v, Hs v) (s₀ s : ℂ)
def integrandW (w : InfinitePlace D.host.F) (c : Gw A w → ℂ) : Gw A w → ℂ :=
  fun g => c g * (hgtW A a w g : ℂ) ^ (s - s₀) * conj ⟪y (.inl w), δ (.inl w) g (x (.inl w))⟫_ℂ
def integrandV (v : FinPl D) (c : Gv A v → ℂ) : Gv A v → ℂ :=
  fun g => c g * (hgtV A L v g : ℂ) ^ (s - s₀) * conj ⟪y (.inr v), δ (.inr v) g (x (.inr v))⟫_ℂ
variable (Sf : Finset (FinPl D)) (ca : ∀ w, Gw A w → ℂ) (cf : ∀ v, Gv A v → ℂ) (ma : ∀ w, Measure (Gw A w))
  (mf : ∀ v, Measure (Gv A v))
def zetaS : ℂ :=
  (∏ w, ∫ g, integrandW A a δ x y s₀ s w (ca w) g ∂ma w) * ∏ v ∈ Sf, ∫ g, integrandV A L δ x y s₀ s v (cf v) g ∂mf v
def ConvLeft (r : ℝ) : Prop :=
  (∀ w, ∃ s₁ : ℝ, s₁ < r ∧ Integrable (integrandW A a δ x y r s₁ w (ca w)) (ma w)) ∧
    ∀ v ∈ Sf, ∃ s₁ : ℝ, s₁ < r ∧ Integrable (integrandV A L δ x y r s₁ v (cf v)) (mf v)
def FactorsOn (c : GA D A → ℂ) : Prop :=
  ∀ g : GA D A, (∀ v ∉ Sf, proj D.sp.cm.sig A.gram v g = 1) →
    c g = (∏ w, ca w (projArch D.sp.cm.sig A.gram w g)) * ∏ v ∈ Sf, cf v (proj D.sp.cm.sig A.gram v g)
def UnitSphOff : Prop :=
  ∀ v ∉ Sf, x (.inr v) = y (.inr v) ∧ ‖x (.inr v)‖ = 1 ∧
    ∀ k : Gv A v, k ∈ stabLoc D.sp.cm.sig A.gram L v → δ (.inr v) k (x (.inr v)) = x (.inr v)
end Local
def EulerShape (D : D7)
    (Case : ∀ (_ : AddChar (AF D.host.F) ℂ) (_ : InfFam D) (A _ : HSp D) (_ _ : (AE D)ˣ →* Circle) (_ : RealMat A) (_ : ℕ)
      (_ : Bool) (_ : Measure (GA D A)) (_ : Set (GA D A → ℂ)), Prop)
    (Val : (ℂ → ℂ) → ℂ → ℂ → Prop) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (A B : HSp D) (χA χB : (AE D)ˣ →* Circle) (sA : RealMat A)
    (sB : RealMat B) (t : ℕ) (cA : CptF A) (a : GL (Fin A.rank) (AE D)) (LA : Lat A) (LB : Lat B) (Sf : Finset (FinPl D))
    (o : Bool) (K₁ K₂ : GA D A → GA D B → ℂ) (c : GA D A → ℂ)
    (ca : ∀ w, Gw A w → ℂ) (cf : ∀ v, Gv A v → ℂ)
    (ma : ∀ w, Measure (Gw A w)) (mf : ∀ v, Measure (Gv A v)) (m : Measure (GA D A)) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure (GA D B)) [ν.IsHaarMeasure]
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : GA D A →* (H →L[ℂ] H))
    (Hs : Formalism.MainNotions.SchurIrreducible.Pl D.host.F → Type) [∀ v, NormedAddCommGroup (Hs v)] [∀ v, InnerProductSpace ℂ (Hs v)]
    (δ : ∀ v, GPl D.sp.cm.sig A.gram v →* (Hs v →L[ℂ] Hs v)) (ξ : ∀ v, Hs v) (tens : (∀ v, Hs v) → H)
    (y₁ y₂ : ∀ v, Hs v) (x₁ x₂ : finVec A θ cA σ) (ι₁ ι₂ : finVec A θ cA σ →ₗ[ℂ] (GA D A → ℂ))
    (par : LFun.Fam D.host.E),

    HidaSetting θ A B sA sB t cA → Doubling.IsMaj A a →
    (∀ τ, (compAt θ τ a.1)ᴴ * (gramAt D A τ * sA τ) * compAt θ τ a.1 = 1) →
    IsSelfDualC A LA → IsSelfDualC B LB →

    (∀ v ∉ Sf, (2 : 𝓞 D.host.F) ∈ v.asIdeal → Formalism.MainNotions.SchurIrreducible.IsSplit (E := D.host.E) v) →
    LFun.UnrOff χA (Sf : Set (FinPl D)) → LFun.UnrOff χB (Sf : Set (FinPl D)) →

    IsRestrictedProd D.sp.cm.sig A.gram LA ma mf m → (∀ v ∉ Sf, mf v (stabLoc D.sp.cm.sig A.gram LA v) = 1) →

    IsKernelPair ψ θ A B χA χB sA sB o (IsSphOff ψ B A LB LA Sf) (IsSphOff ψ A B LA LB Sf) K₁ K₂ c →
    FactorsOn A Sf ca cf c →

    IsIrrUnitary σ → IsFactorisation D.sp.cm.sig A.gram δ ξ σ tens →
    LFun.HasParamOffAd D.sp.cm.sig A.gram LA (Sf : Set (FinPl D)) (toRep σ) par →
    Formalism.MainNotions.KudlaSiegelWeil.Restr ξ y₁ → Formalism.MainNotions.KudlaSiegelWeil.Restr ξ y₂ → (x₁ : H) = tens y₁ → (x₂ : H) = tens y₂ →
    UnitSphOff A LA δ y₁ y₂ Sf →
    formHom A θ cA m σ ≠ ⊥ → ι₁ ∈ formHom A θ cA m σ → ι₂ ∈ formHom A θ cA m σ →
    Case ψ θ A B χA χB sA t o m (Set.range ι₁ ∪ Set.range ι₂) →

    ConvLeft A LA a δ y₁ y₂ Sf ca cf ma mf (t / 2) →
    let L : ℂ → ℂ := fun s => LFun.LSD D Sf par χB (s + 1 / 2)
    let d : ℂ → ℂ := fun s => LFun.dSfun D.host.E (Sf : Set (FinPl D)) A.rank B.rank s
    let Z : ℂ → ℂ := fun s => zetaS A LA a δ y₁ y₂ (t / 2) s Sf ca cf ma mf
    let ip : ℂ := petersson B ν (lift m K₁ (ι₁ x₁)) (lift m K₂ (ι₂ x₂))
    LiftConv m ν K₁ (ι₁ x₁) ∧ LiftConv m ν K₂ (ι₂ x₂) ∧
      (∃ z, Val (fun s => L s / d s * Z s) (t / 2) z ∧ ip = volQ B ν * conj (beF m ι₁ ι₂) * z) ∧
      ∀ l, HolValueAt L (t / 2) l → ip = volQ B ν * conj (beF m ι₁ ι₂) * (l / d (t / 2) * Z (t / 2))
def EulerForm (D : D7) : Prop :=
  EulerShape D (fun _ _ A B _ _ _ t _ _ _ => (wittIndex B = 0 ∨ wittIndex B < t) ∧ (wittIndex B = 0 ∨ A.rank < t))
    HolValueAt
def LowerLiftsVanish (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (A B : HSp D) (χA χB : (AE D)ˣ →* Circle)
    (sA : RealMat A) (o : Bool) (m : Measure (GA D A)) (U : Set (GA D A → ℂ)) : Prop :=
  ∀ (i : ℕ) (hi : i ≤ wittIndex B), 1 ≤ i → ∀ (s' : RealMat (minusHyp B i hi))
    (K K' : GA D A → GA D (minusHyp B i hi) → ℂ) (c : GA D A → ℂ),
    (∀ τ, IsCartanInv (gramAt D (minusHyp B i hi) τ) (s' τ)) →
    IsKernelPair ψ θ A (minusHyp B i hi) χA χB sA s' o (fun _ => True) (fun _ => True) K K' c →
    ∀ f ∈ U, lift m K f = 0
def TowerForm (D : D7) : Prop :=
  EulerShape D (fun ψ θ A B χA χB sA t o m U => 0 < wittIndex B ∧ wittIndex B < t ∧ t ≤ A.rank ∧
    LowerLiftsVanish ψ θ A B χA χB sA o m U) ValueAt
def RallisFormula (D : D7) : Prop := Convergent D ∧ EulerForm D ∧ TowerForm D
example {A B : HSp D} (m : Measure (GA D A)) (K : GA D A → GA D B → ℂ) (f : GA D A → ℂ) (z : ℂ) (h : GA D B) :
    lift m K (z • f) h = conj z * lift m K f h := by
  simp only [lift, petersson, pet, AutomorphicL2Unitary.descend, Pi.smul_apply, smul_eq_mul, map_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun q => by ring)
example {A B : HSp D} {t : ℕ} (hb : B.rank = A.rank + t) (ht : A.rank < t) : wittIndex B < t := by
  have := two_mul_wittIndex_le B
  omega
example {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {sS : RealMat S} {sT : RealMat T} {LS : Lat S}
    {LT : Lat T} {Φ : WO S T → ℂ} (h : IsVacO ψ θ S T sS sT LS LT Φ) :
    IsFockVec ψ θ S T sS sT Φ ∧ IsSphOff ψ S T LS LT ∅ Φ := by
  refine ⟨⟨h.2.theta, 1, fun l hl => ?_⟩, by simpa [IsSphOff] using h.2.lat⟩
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hl
  exact h.2.fock p.1 p.2
end GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift
end


