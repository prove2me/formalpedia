-- Prove2me | Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:08:08.657106+00:00
-- url     : https://prove2.me/theorems/2fd77f3d-9f48-5041-b486-5608a16d6422
-- title:
--   Exists Unitary Supported At Place Of Mul Eq Idem
-- statement:
--   Definitions and structural lemmas for Exists Unitary Supported At Place Of Mul Eq Idem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsUnitarySupportedAtPlaceOfMulEqIdem.lean

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContrFactor
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_9b.hex_39.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ReflectionBoostMatrixConjTransposeMulSelf
import Definitions.hex_f3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearOfBilinearSchwartzBruhatProduct
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_08.hex_8d.Thm_GlobalTheory_LocFlat_CFac_mulLC_apply
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocFlat.CFac.mulLC_apply
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocMod
structure Place (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] where

  e : AE D
  split : IsSplitIdem D e

  π : AE D →+* k

  ι : k →+ AE D
  π_ι : ∀ x, π (ι x) = x
  ι_π : ∀ a, ι (π a) = e * a
  cont_π : Continuous π
  cont_ι : Continuous ι
structure Frame (k : Type) [Field k] (N : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y] where

  β : Matrix (Fin N) Y k

  γ : Matrix Y (Fin N) k
  βγ : β * γ = 1
  γβ : γ * β = 1
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
namespace Place
def pr (a : D.host.E) : k := p.π (incA D a)
def xi : k := p.pr D.host.xi0
def IsChar (ψ : AddChar (AF D.host.F) ℂ) (ψk : AddChar k Circle) : Prop :=
  ∀ x, (ψk x : ℂ) = psiE ψ (incA D D.host.xi0 * p.ι x)
def IsComp (χ : (AE D)ˣ →* Circle) (μ : kˣ →* ℂˣ) : Prop :=
  ∀ (x : kˣ) (a : (AE D)ˣ), (a : AE D) = p.ι x + (1 - p.e) → (μ x : ℂ) = χ a
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
def up {S T : HSp D} (FS : Frame k S.rank Y') (FT : Frame k T.rank Y) (x : Matrix Y Y' k) : WO S T :=
  (FT.β * x * FS.γ).map p.ι
def down {S T : HSp D} (FS : Frame k S.rank Y') (FT : Frame k T.rank Y) (z : WO S T) : Matrix Y Y' k :=
  FT.γ * (z : Matrix (Fin T.rank) (Fin S.rank) (AE D)).map p.π * FS.β
def IsLoc {S : HSp D} (F : Frame k S.rank Y) (g : GA D S) (gk : GL Y k) : Prop :=
  SuppAt p.e S g ∧ (mt S g).map p.π = F.β * gk.val * F.γ
structure IsModel (ψ : AddChar (AF D.host.F) ℂ) {S T : HSp D} (FS : Frame k S.rank Y') (FT : Frame k T.rank Y)
    (Tm : SB (Matrix Y Y' k) →ₗ[ℂ] (WO S T → ℂ)) : Prop where

  theta : ∀ Φ, IsThetaFunO ψ S T (Tm Φ)

  trans : ∀ (x : Matrix Y Y' k) Φ Φ', (∀ t, Φ'.1 t = Φ.1 (t + x)) → Tm Φ' = heisO ψ S T (p.up FS FT x) (Tm Φ)

  modul : ∀ (y : WO S T), IsHalf (cA D p.e) y → ∀ Φ Φ', (∀ t, Φ'.1 t = ψ (symplO S T (p.up FS FT t) y) * Φ.1 t) →
    Tm Φ' = heisO ψ S T y (Tm Φ)
variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
def hz {ρ : ℕ} (B : BesLev D ρ) : k := p.pr (star B.ζ ⬝ᵥ B.L.gram *ᵥ B.ζ)
def IsCoreFrame {ρ : ℕ} (B : BesLev D ρ) (s : k) (FA : Frame k B.A.rank n) (F : Frame k B.V₀.rank (n ⊕ Unit)) : Prop :=
  (∀ r a, F.β r (Sum.inl a) = (B.o.iA.map p.pr * FA.β) r a) ∧ ∀ r, F.β r (Sum.inr ()) = s * p.pr (vecB B.o B.ζ r)
def IsBesFrame {ρ : ℕ} (B : BesLev D ρ) (s : k) (FA : Frame k B.A.rank n) (F : Frame k B.V.rank (n ⊕ Fin c)) : Prop :=
  c = 2 * ρ + 1 ∧ (∀ r a, F.β r (Sum.inl a) = ((B.d.i₀ * B.o.iA).map p.pr * FA.β) r a) ∧
    (∀ (i : Fin ρ) (j : Fin c), j.val = i.val → ∀ r, F.β r (Sum.inr j) = s * p.xi ^ (ρ - i.val) * p.pr (B.d.e r i)) ∧
    (∀ j : Fin c, j.val = ρ → ∀ r, F.β r (Sum.inr j) = s * p.pr ((B.d.i₀ *ᵥ vecB B.o B.ζ) r)) ∧
    ∀ (i : Fin ρ) (j : Fin c), j.val + i.val = 2 * ρ → ∀ r,
      F.β r (Sum.inr j) = s * (-p.hz B / p.xi) * (-1 / p.xi) ^ (ρ - 1 - i.val) * p.pr (B.d.e' r i)
def IsJacFrame {ρ : ℕ} (J : JacLev D ρ) (s hh : k) (F₀ : Frame k J.W₀.rank n) (F : Frame k J.W.rank (n ⊕ Fin c)) : Prop :=
  c = 2 * ρ ∧ (∀ r a, F.β r (Sum.inl a) = (J.d.i₀.map p.pr * F₀.β) r a) ∧
    (∀ (i : Fin ρ) (j : Fin c), j.val = i.val → ∀ r, F.β r (Sum.inr j) = s * p.xi ^ (ρ - i.val) * p.pr (J.d.e r i)) ∧
    ∀ (i : Fin ρ) (j : Fin c), j.val + i.val + 1 = 2 * ρ → ∀ r,
      F.β r (Sum.inr j) = s * (hh / p.xi) * (-1 / p.xi) ^ (ρ - 1 - i.val) * p.pr (J.d.e' r i)
end Place
def Frame.ofGL {N : ℕ} (g : GL (Fin N) k) : Frame k N (Fin N) := ⟨g.val, (g⁻¹).val, by simp, by simp⟩
instance Frame.nonempty (N : ℕ) : Nonempty (Frame k N (Fin N)) := ⟨Frame.ofGL 1⟩
example : (Frame.ofGL (1 : GL (Fin 2) k)).β = 1 := rfl
def Place.ofSplitPt (q : GlobalTheory.FinPl.SplitPt D k) : Place D k :=
  ⟨q.e, q.split, q.pr, q.sec, q.pr_sec, q.sec_pr, q.cont_pr, q.cont_sec⟩
def Frame.ofFinPl {q : GlobalTheory.FinPl.SplitPt D k} {S : HSp D} {n : Type} [Fintype n] [DecidableEq n]
    (F : GlobalTheory.FinPl.Frame q S n) : Frame k S.rank n := ⟨F.b, F.b', F.bb', F.b'b⟩
example {n : Type} [Fintype n] [DecidableEq n] (B : BesLev D 1) (s : k) (FA : Frame k B.A.rank n)
    (F : Frame k B.V.rank (n ⊕ Fin 3)) (h : p.IsBesFrame B s FA F) (r) :
    F.β r (Sum.inr 0) = s * p.xi * p.pr (B.d.e r 0) ∧ F.β r (Sum.inr 1) = s * p.pr ((B.d.i₀ *ᵥ vecB B.o B.ζ) r) ∧
      F.β r (Sum.inr 2) = -(s * (p.hz B / p.xi)) * p.pr (B.d.e' r 0) := by
  refine ⟨by simpa using h.2.2.1 0 0 rfl r, h.2.2.2.1 1 rfl r, ?_⟩
  rw [h.2.2.2.2 0 2 rfl r]
  simp [neg_div]
example {n : Type} [Fintype n] [DecidableEq n] (J : JacLev D 1) (s hh : k) (F₀ : Frame k J.W₀.rank n)
    (F : Frame k J.W.rank (n ⊕ Fin 2)) (h : p.IsJacFrame J s hh F₀ F) (r) :
    F.β r (Sum.inr 0) = s * p.xi * p.pr (J.d.e r 0) ∧ F.β r (Sum.inr 1) = s * (hh / p.xi) * p.pr (J.d.e' r 0) :=
  ⟨by simpa using h.2.2.1 0 0 rfl r, by simpa using h.2.2.2 0 1 rfl r⟩
namespace Witness
open GlobalTheory.SplitHalf
open scoped Topology
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {S T : HSp D}
  (FS : Frame k S.rank Y') (FT : Frame k T.rank Y)
theorem up_add (x y) : p.up FS FT (x + y) = p.up FS FT x + p.up FS FT y := by
  unfold Place.up
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.map_add _ (map_add p.ι)]
theorem down_add (x y) : p.down FS FT (x + y) = p.down FS FT x + p.down FS FT y := by
  unfold Place.down
  rw [Matrix.map_add _ (map_add p.π), Matrix.mul_add, Matrix.add_mul]
def upH : Matrix Y Y' k →+ WO S T := AddMonoidHom.mk' (p.up FS FT) (up_add p FS FT)
def downH : WO S T →+ Matrix Y Y' k := AddMonoidHom.mk' (p.down FS FT) (down_add p FS FT)
open Classical in

def ext : SB (Matrix Y Y' k) →ₗ[ℂ] (WO S T → ℂ) where
  toFun Φ t := if IsHalf p.e t then Φ.1 (p.down FS FT t) else 0
  map_add' Φ Ψ := by funext t; simp only [Pi.add_apply, Submodule.coe_add]; split_ifs <;> simp
  map_smul' c Φ := by funext t; simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply]; split_ifs <;> simp
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
include hS hT
omit hS hT
def mkFrame {N : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (β : Matrix (Fin N) Z k) (γ : Matrix Z (Fin N) k)
    (h : β * γ = 1) (hc : N = Fintype.card Z) : Frame k N Z :=
  ⟨β, γ, h, (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp [hc])).1 h⟩
def prH : D.host.E →+* k := p.π.comp (incA D)
end Witness
def OmLoc (D : D7) : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)
    (χS χT : (AE D)ˣ →* Circle) (ω : Om S T), IsWeilDatumO ψ S T χS χT ω →
  ∀ (μS μT : kˣ →* ℂˣ), p.IsComp χS μS → p.IsComp χT μT →
  ∀ (Y Y' : Type) [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (FS : Frame k S.rank Y') (FT : Frame k T.rank Y)
    (Tm : SB (Matrix Y Y' k) →ₗ[ℂ] (WO S T → ℂ)), p.IsModel ψ FS FT Tm →
  ∀ g gk h hk, p.IsLoc FS g gk → p.IsLoc FT h hk → ∀ Φ Φ' : SB (Matrix Y Y' k),
    Φ'.1 = (((μS * μT⁻¹) (Matrix.GeneralLinearGroup.det gk) : ℂˣ) : ℂ) • om μS⁻¹ gk hk Φ.1 → ω (g, h) (Tm Φ) = Tm Φ'
def FlatBF (D : D7) : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (p : Place D k) (ν : Measure k), ν.IsAddHaarMeasure →
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (ψk : AddChar k Circle), p.IsChar ψ ψk →
  ∀ (ρ : ℕ) (B : BesLev D ρ) (J : JacLev D ρ) (st : StepBF ψ B J) (s : k), s ≠ 0 →
  ∀ (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (c : ℕ)
    (FA : Frame k B.A.rank n') (F₀ : Frame k B.V₀.rank (n' ⊕ Unit)) (FV : Frame k B.V.rank (n' ⊕ Fin (c + 1)))
    (G₀ : Frame k J.W₀.rank n) (FW : Frame k J.W.rank (n ⊕ Fin c)),
    p.IsCoreFrame B s FA F₀ → p.IsBesFrame B s FA FV → p.IsJacFrame J s (p.hz B) G₀ FW →
  ∀ Tm, p.IsModel ψ FV FW Tm → ∃ T₀, p.IsModel ψ F₀ G₀ T₀ ∧ ∀ Φ (Ψ : SB (Matrix n (n' ⊕ Unit) k)),
    Ψ.1 = GlobalTheory.LocFlat.flCol ψk ν (ρ + 1) Φ.1 → flatBF st (Tm Φ) = T₀ Ψ
def FlatFB (D : D7) : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (p : Place D k) (ν : Measure k), ν.IsAddHaarMeasure →
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (ψk : AddChar k Circle), p.IsChar ψ ψk →
  ∀ (σ : ℕ) (J : JacLev D (σ + 1)) (B : BesLev D σ) (st : StepFB ψ J B) (s : k), s ≠ 0 →
  ∀ (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (c : ℕ)
    (G₀ : Frame k J.W₀.rank n') (FW : Frame k J.W.rank (n' ⊕ Fin (c + 1)))
    (FA : Frame k B.A.rank n) (F₀ : Frame k B.V₀.rank (n ⊕ Unit)) (FV : Frame k B.V.rank (n ⊕ Fin c)),
    p.IsJacFrame J s (-p.xi ^ 2 * p.hz B) G₀ FW → p.IsCoreFrame B (s * p.xi) FA F₀ → p.IsBesFrame B (s * p.xi) FA FV →
  ∀ Tm, p.IsModel ψ FW FV Tm → ∃ T₀, p.IsModel ψ G₀ F₀ T₀ ∧ ∀ Φ (Ψ : SB (Matrix (n ⊕ Unit) n' k)),
    Ψ.1 = GlobalTheory.LocFlat.flRow ψk ν (σ + 1) Φ.1 → flatFB st (Tm Φ) = T₀ Ψ
def Place.IsBiModel (ψ : AddChar (AF D.host.F) ℂ) {A S A' : HSp D} {n n' n'' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype n''] [DecidableEq n''] (FA : Frame k A.rank n') (FS : Frame k S.rank n) (FA' : Frame k A'.rank n'')
    (Λ : SB (Matrix n n' k × Matrix n'' n k) →ₗ[ℂ] (WO A S → WO S A' → ℂ)) : Prop :=
  (∀ (Ξ₂ : SB (Matrix n'' n k)) (v : WO S A'), ∃ T₁, p.IsModel ψ FA FS T₁ ∧
    ∀ (Ξ₁ : SB (Matrix n n' k)) Ξ, (∀ q, Ξ.1 q = Ξ₁.1 q.1 * Ξ₂.1 q.2) → ∀ u, Λ Ξ u v = T₁ Ξ₁ u) ∧
  ∀ (Ξ₁ : SB (Matrix n n' k)) (u : WO A S), ∃ T₂, p.IsModel ψ FS FA' T₂ ∧
    ∀ (Ξ₂ : SB (Matrix n'' n k)) Ξ, (∀ q, Ξ.1 q = Ξ₁.1 q.1 * Ξ₂.1 q.2) → ∀ v, Λ Ξ u v = T₂ Ξ₂ v
def ContrLoc (D : D7) : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (p : Place D k) (ν : Measure k), ν.IsAddHaarMeasure →
  ∀ (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (ψk : AddChar k Circle), p.IsChar ψ ψk →
  ∀ (ρ σ : ℕ) (B : BesLev D ρ) (B' : BesLev D σ) (l : Link B B'.L B'.ζ) (S : HSp D) (vL : VolM D B'.L.rank S.rank) (s : k), s ≠ 0 →
  ∀ (n n' n'' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n''] [DecidableEq n'']
    (FA : Frame k B.A.rank n') (F₀ : Frame k B.V₀.rank (n' ⊕ Unit)) (FS : Frame k S.rank n)
    (FA' : Frame k B'.A.rank n'') (F₀' : Frame k B'.V₀.rank (n'' ⊕ Unit)),
    p.IsCoreFrame B s FA F₀ → p.IsCoreFrame B' (s * p.xi) FA' F₀' →
  ∀ T₁ T₂, p.IsModel ψ F₀ FS T₁ → p.IsModel ψ FS F₀' T₂ →
    ∃ Λ : SB (Matrix n n' k × Matrix n'' n k) →ₗ[ℂ] (WO B.A S → WO S B'.A → ℂ), p.IsBiModel ψ FA FS FA' Λ ∧
      ∀ Ψ₁ Ψ₂, ∃ Ξ : SB (Matrix n n' k × Matrix n'' n k),
        Ξ.1 = GlobalTheory.LocFlat.contr ψk ν Ψ₁.1 Ψ₂.1 ∧ GlobalTheory.Unf.contr l S vL (T₁ Ψ₁) (T₂ Ψ₂) = Λ Ξ
def MixTLoc (D : D7) : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (p : Place D k) (ν : Measure k), ν.IsAddHaarMeasure →
  ∀ (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) →
  ∀ (S T T₀ : HSp D) (σ : ℕ) (d : HypDec T T₀ σ) (vT : VolM D σ S.rank)
    (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (FS : Frame k S.rank n') (G₀ : Frame k T₀.rank n)
    (FT : Frame k T.rank (n ⊕ (Fin σ ⊕ Fin σ))),
    FT.β = fromCols (d.i₀.map p.pr * G₀.β) (fromCols (d.e.map p.pr) (d.e'.map p.pr)) →
  ∀ Tm, p.IsModel ψ FS FT Tm → ∀ y : Mx D S.rank σ, ∃ T₀m, p.IsModel ψ FS G₀ T₀m ∧
    ∀ y' : Mx D S.rank σ, (∀ i j, (p.e + cA D p.e) * (y' - y) i j = (y' - y) i j) →
    ∀ Φ, ∃ Ψ : SB (Matrix n n' k), d.mixT S ψ vT.μ vT.𝓕 (Tm Φ) y' = T₀m Ψ ∧ ∀ x₀, Ψ.1 x₀ =
      ∫ ξ : Matrix (Fin σ) n' k, Φ.1 (fromRows x₀ (fromRows ξ (p.down FS FT (d.incAdj S y')).toRows₂.toRows₂)) *
        ψ (symplO S T (p.up FS FT (fromRows 0 (fromRows ξ 0))) (d.incAdj S y')) ∂(volM ν (Fin σ) n')
def MixSLoc (D : D7) : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (p : Place D k) (ν : Measure k), ν.IsAddHaarMeasure →
  ∀ (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) →
  ∀ (S S₀ T : HSp D) (ρ : ℕ) (d : HypDec S S₀ ρ) (vS : VolM D T.rank ρ)
    (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (G₀ : Frame k S₀.rank n') (FT : Frame k T.rank n)
    (FS : Frame k S.rank (n' ⊕ (Fin ρ ⊕ Fin ρ))),
    FS.β = fromCols (d.i₀.map p.pr * G₀.β) (fromCols (d.e.map p.pr) (d.e'.map p.pr)) →
  ∀ Tm, p.IsModel ψ FS FT Tm → ∀ x : Mx D T.rank ρ, ∃ T₀m, p.IsModel ψ G₀ FT T₀m ∧
    ∀ x' : Mx D T.rank ρ, (∀ i j, (p.e + cA D p.e) * (x' - x) i j = (x' - x) i j) →
    ∀ Φ, ∃ Ψ : SB (Matrix n n' k), d.mixS T ψ vS.μ vS.𝓕 (Tm Φ) x' = T₀m Ψ ∧ ∀ x₀, Ψ.1 x₀ =
      ∫ b : Matrix n (Fin ρ) k, Φ.1 (fromCols x₀ (fromCols (p.down FS FT (d.extX T x')).toCols₂.toCols₁ b)) *
        ψ (symplO S T (p.up FS FT (fromCols 0 (fromCols 0 b))) (d.extX T x')) ∂(volM ν n (Fin ρ))
end GlobalTheory.LocMod
end


