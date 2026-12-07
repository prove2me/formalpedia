-- Prove2me | Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T20:47:09.232623+00:00
-- url     : https://prove2.me/theorems/1b344b0f-22bc-5134-bb83-4c13dac66d00
-- title:
--   Witt Small Group Embedding Mem Pointwise Stabilizer Iso
-- statement:
--   Definitions and structural lemmas for Witt Small Group Embedding Mem Pointwise Stabilizer Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/WittSmallGroupEmbeddingMemPointwiseStabilizerIso.lean

import Mathlib
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_9f.hex_d2.Thm_GlobalTheory_MixModel_HypDec_extX_nC
import Theorems.hex_05.hex_8f.Thm_GlobalTheory_MixModel_HypDec_nB_j0
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_MixModel_HypDec_nB_jX
import Theorems.hex_a0.hex_59.Thm_GlobalTheory_MixModel_HypDec_nB_zero
import Theorems.hex_6d.hex_d0.Thm_GlobalTheory_MixModel_HypDec_nC_add
import Theorems.hex_6d.hex_49.Thm_GlobalTheory_MixModel_HypDec_nC_inv
import Theorems.hex_40.hex_91.Thm_GlobalTheory_MixModel_HypDec_nC_j0
import Theorems.hex_a6.hex_07.Thm_GlobalTheory_MixModel_HypDec_nC_zero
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
import Theorems.hex_dc.hex_2e.Thm_GlobalTheory_MixModel_cT_sig
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_1e.hex_36.Thm_GlobalTheory_MixModel_gram_conjTranspose
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_09.hex_c0.Thm_GlobalTheory_MixModel_ratMx_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_c1.hex_9f.Thm_GlobalTheory_MixModel_symplOH_zero_right
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_OrientedHeis_symplOH_add_right
import Theorems.hex_3f.hex_f3.Thm_GlobalTheory_OrientedHeis_symplOH_self
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory.MixModel
open GlobalTheory.BesselChar (superSum)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MixPer
variable {D : D7}
def psiE (ψ : AddChar (AF D.host.F) ℂ) (x : AE D) : ℂ := ψ (Algebra.trace (AF D.host.F) (AE D) x)
def UX (D : D7) (ρ : ℕ) : Subgroup (GL (Fin ρ) (AE D)) := GlobalTheory.UniIndexPrime.uniSub ρ (AE D)
scoped instance measUX (ρ : ℕ) : MeasurableSpace (UX D ρ) := borel _
def UXQ (D : D7) (ρ : ℕ) : Subgroup (UX D ρ) where
  carrier := {u | u.1.1 ∈ ratMx D ρ ρ ∧ (u.1⁻¹).1 ∈ ratMx D ρ ρ}
  one_mem' := ⟨ratMx_one, ratMx_one⟩
  mul_mem' := fun {a b} ha hb => ⟨ratMx_mul ha.1 hb.1, by
    rw [Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul]; exact ratMx_mul hb.2 ha.2⟩
  inv_mem' := fun {a} ha => ⟨ha.2, ha.1⟩
def IsUnitU (D : D7) (ρ : ℕ) (ν : Measure (UX D ρ)) : Prop :=
  ν.IsHaarMeasure ∧ ∃ 𝓤 : Set (UX D ρ), IsFundamentalDomain (UXQ D ρ) 𝓤 ν ∧ ν 𝓤 = 1
def upSum {ρ : ℕ} (T : Mx D ρ ρ) : AE D := ∑ i : Fin ρ, ∑ j : Fin ρ, if j.1 = i.1 + 1 then T i j else 0
def ell (D : D7) (ρ : ℕ) : Fin ρ → AE D := fun i => if i.1 + 1 = ρ then 1 else 0
def psiUni (ψ : AddChar (AF D.host.F) ℂ) {ρ : ℕ} (u : GL (Fin ρ) (AE D)) : ℂ := psiE ψ (upSum u.1)
def fixer (T : HSp D) {k : ℕ} (x : Mx D T.rank k) : Subgroup (GA D T) where
  carrier := {g | mt T g ⬝ x = x}
  one_mem' := by change mt T 1 ⬝ x = x; rw [mt_one, Matrix.one_mul]
  mul_mem' := fun {a b} ha hb => by
    change mt T (a * b) ⬝ x = x
    rw [mt_mul, Matrix.mul_assoc, show mt T b ⬝ x = x from hb, show mt T a ⬝ x = x from ha]
  inv_mem' := fun {a} ha => by
    change mt T a⁻¹ ⬝ x = x
    conv_lhs => rw [← show mt T a ⬝ x = x from ha]
    rw [← Matrix.mul_assoc, mt_inv_mul, Matrix.one_mul]
theorem mem_fixer {T : HSp D} {k : ℕ} {x : Mx D T.rank k} {g : GA D T} : g ∈ fixer T x ↔ mt T g ⬝ x = x := Iff.rfl
section Groups
variable {S S₀ A L : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (o : OrthDec S₀ A L)
abbrev flagN : Subgroup (GA D S) := NFlag S d.e
def radX : Subgroup (GA D S) := flagN d ⊓ fixer S d.jX
def centre : Subgroup (GA D S) where
  carrier := Set.range d.nC
  one_mem' := ⟨0, d.nC_zero⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, d.nC_add a b⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, (d.nC_inv a).symm⟩
def embA : GA D A →* GA D S := d.emb0.comp (o.emb.comp (MonoidHom.inl _ _))
def jacGrp : Subgroup (GA D S) := flagN d ⊔ d.emb0.range
def besGrp : Subgroup (GA D S) := flagN d ⊔ (embA d o).range
def stabX : Subgroup (GA D S) := fixer S d.jX
end Groups
def semiMeas {G H : Type} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H] (N : Subgroup G) (s : H →* G)
    (μ : Measure H) (ν : Measure N) : Measure (N ⊔ s.range : Subgroup G) :=
  (μ.prod ν).map fun p : H × N =>
    ⟨p.2.1 * s p.1, mul_mem (Subgroup.mem_sup_left p.2.2) (Subgroup.mem_sup_right ⟨p.1, rfl⟩)⟩
def AbsConv {H N : Type} [MeasurableSpace H] [MeasurableSpace N] (μ : Measure H) (𝓕 : Set H) (ν : Measure N) (𝓝 : Set N)
    (K : H → N → ℂ) : Prop :=
  Integrable (Function.uncurry K) ((μ.restrict 𝓕).prod (ν.restrict 𝓝))
section Chars
variable (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
def blockX (g : GA D S) : Mx D ρ ρ := d.pX ⬝ (mt S g ⬝ d.jX)
def coefX (z : Fin S₀.rank → D.host.E) (g : GA D S) : Fin ρ → AE D := (d.pX ⬝ (mt S g ⬝ d.j0)) *ᵥ ratV z
def psiFlag (n : GA D S) : ℂ := psiE ψ (upSum (blockX d n))
def simpleSum (z : Fin S₀.rank → D.host.E) (n : GA D S) : AE D := upSum (blockX d n) + ell D ρ ⬝ᵥ coefX d z n
def psiBes (θ : D.host.E) (z : Fin S₀.rank → D.host.E) (n : GA D S) : ℂ := psiE ψ (incA D θ * simpleSum d z n)
end Chars
def zEll (T : HSp D) (ρ : ℕ) (z : Fin T.rank → D.host.E) : Mx D T.rank ρ := vecMulVec (ratV z) (ell D ρ)
def yZero (S : HSp D) (ρ : ℕ) (z : Fin S.rank → D.host.E) : Mx D S.rank ρ := -zEll S ρ z
def xZero {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) : Mx D T.rank ρ := d.jX
def xLast {T T₀ : HSp D} {σ : ℕ} (d : HypDec T T₀ σ) (z' : Fin T₀.rank → D.host.E) : Mx D T.rank (σ + 1) :=
  Matrix.of fun k => Fin.snoc (α := fun _ => AE D) (d.jX k) ((d.j0 *ᵥ ratV z') k)
def vecB {S₀ A L : HSp D} (o : OrthDec S₀ A L) (ζ : Fin L.rank → D.host.E) : Fin S₀.rank → D.host.E := o.iB *ᵥ ζ
section JacT
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)
def ptT (n : GA D T) : WO S T₀ := d.p0 ⬝ (mt T n⁻¹ ⬝ d.incAdj S y)
def cenT (n : GA D T) : AF D.host.F := symplOH S T (d.incAdj S y) (mt T n⁻¹ ⬝ d.incAdj S y)
def jacT (n : GA D T) (f : WO S T₀ → ℂ) : WO S T₀ → ℂ := ψ (cenT d S y n) • heisO ψ S T₀ (ptT d S y n) f
end JacT
section JacS
variable (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (T : HSp D) (x : Mx D T.rank ρ)
def ptS (n : GA D S) : WO S₀ T := d.extX T x ⬝ mt S n ⬝ d.j0
def cenS (n : GA D S) : AF D.host.F := symplOH S T (d.extX T x) (d.extX T x ⬝ mt S n)
def jacS (n : GA D S) (f : WO S₀ T → ℂ) : WO S₀ T → ℂ := ψ (cenS d T x n) • heisO ψ S₀ T (ptS d T x n) f
end JacS
abbrev Om (S T : HSp D) : Type := GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)
def thetaJT (ψ : AddChar (AF D.host.F) ℂ) {W W₀ L : HSp D} {ρ : ℕ} (dW : HypDec W W₀ ρ) (ζ : Fin L.rank → D.host.E)
    (omz : Om L W₀) (Φz : WO L W₀ → ℂ) (n : GA D W) (h : GA D W₀) : ℂ :=
  jacT ψ dW L (yZero L ρ ζ) n (omz (1, h) Φz) 0
def thetaJS (ψ : AddChar (AF D.host.F) ℂ) {V V₀ L' : HSp D} {ρ : ℕ} (dV : HypDec V V₀ ρ) (ζ' : Fin L'.rank → D.host.E)
    (omz : Om V₀ L') (Φ₀ : WO V₀ L' → ℂ) (n : GA D V) (h : GA D V₀) : ℂ :=
  jacS ψ dV L' (zEll L' ρ ζ') n (omz (h, 1) Φ₀) 0
section Lift
variable {S T : HSp D} (om : Om S T)
def liftS (ν : Measure (GA D T)) (𝓕 : Set (GA D T)) (G : GA D T → ℂ) (f : WO S T → ℂ) : GA D S → ℂ :=
  Formalism.IndefR.Lift.liftInt ν 𝓕 (thetaKO om) f G
def liftT (μ : Measure (GA D S)) (𝓕 : Set (GA D S)) (φ : GA D S → ℂ) (f : WO S T → ℂ) : GA D T → ℂ :=
  Formalism.IndefR.Lift.liftInt μ 𝓕 (fun h g f => thetaKO om g h f) f φ
end Lift
def rTrans {G : Type} [Mul G] (h : G) (F : G → ℂ) : G → ℂ := fun g => F (g * h)
section Bessel
variable (ψ : AddChar (AF D.host.F) ℂ) (θ : D.host.E) {V V₀ A L : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (o : OrthDec V₀ A L)
  (ζ : Fin L.rank → D.host.E)
def besFun (φ : GA D A → ℂ) (f : GA D V → ℂ) (h : GA D A) (n : flagN d) : ℂ :=
  φ h * f (n.1 * embA d o h) * star (psiBes ψ d θ (vecB o ζ) n.1)
def besPer (μ : Measure (GA D A)) (𝓕 : Set (GA D A)) (ν : Measure (flagN d)) (𝓝 : Set (flagN d))
    (φ : GA D A → ℂ) (f : GA D V → ℂ) : ℂ :=
  ∫ h in 𝓕, ∫ n in 𝓝, besFun ψ θ d o ζ φ f h n ∂ν ∂μ
end Bessel
section FJT
variable (ψ : AddChar (AF D.host.F) ℂ) {W W₀ V₀ A L : HSp D} {ρ : ℕ} (dW : HypDec W W₀ ρ)
def fjFun (ζ : Fin L.rank → D.host.E) (omz : Om L W₀) (φ' : GA D W₀ → ℂ) (G' : GA D W → ℂ) (Φz : WO L W₀ → ℂ)
    (h : GA D W₀) (n : flagN dW) : ℂ :=
  φ' h * G' (n.1 * dW.emb0 h) * thetaJT ψ dW ζ omz Φz n.1 h * star (psiFlag ψ dW n.1)
def fjPer (ζ : Fin L.rank → D.host.E) (omz : Om L W₀) (μ : Measure (GA D W₀)) (𝓕 : Set (GA D W₀))
    (ν : Measure (flagN dW)) (𝓝 : Set (flagN dW)) (φ' : GA D W₀ → ℂ) (G' : GA D W → ℂ) (Φz : WO L W₀ → ℂ) : ℂ :=
  ∫ h in 𝓕, ∫ n in 𝓝, fjFun ψ dW ζ omz φ' G' Φz h n ∂ν ∂μ
variable (o : OrthDec V₀ A L) (ζ : Fin L.rank → D.host.E) (om : Om V₀ W₀)
def opA (n : GA D W) (h : GA D W₀) (Ξ : WO V₀ W₀ → ℂ) : WO V₀ W₀ → ℂ :=
  jacT ψ dW V₀ (yZero V₀ ρ (vecB o ζ)) n (om (1, h) Ξ)
def fjKer (Ξ : WO V₀ W₀ → ℂ) (h₀ : GA D A) (n : GA D W) (h : GA D W₀) : ℂ :=
  om (o.emb (h₀, 1), 1) (opA ψ dW o ζ om n h Ξ) 0
def fjAllFun (μA : Measure (GA D A)) (𝓕A : Set (GA D A)) (φ : GA D A → ℂ) (G' : GA D W → ℂ) (Ξ : WO V₀ W₀ → ℂ)
    (h : GA D W₀) (n : flagN dW) : ℂ :=
  G' (n.1 * dW.emb0 h) * star (psiFlag ψ dW n.1) * ∫ h₀ in 𝓕A, φ h₀ * fjKer ψ dW o ζ om Ξ h₀ n.1 h ∂μA
def fjAll (μA : Measure (GA D A)) (𝓕A : Set (GA D A)) (μ : Measure (GA D W₀)) (𝓕 : Set (GA D W₀))
    (ν : Measure (flagN dW)) (𝓝 : Set (flagN dW)) (φ : GA D A → ℂ) (G' : GA D W → ℂ) (Ξ : WO V₀ W₀ → ℂ) : ℂ :=
  ∫ h in 𝓕, ∫ n in 𝓝, fjAllFun ψ dW o ζ om μA 𝓕A φ G' Ξ h n ∂ν ∂μ
end FJT
section FJS
variable (ψ : AddChar (AF D.host.F) ℂ) {V V₀ L' : HSp D} {ρ : ℕ} (dV : HypDec V V₀ ρ)
def fjSrcKerFun (Th : GA D V → GA D V₀ → ℂ) (f : GA D V → ℂ) (h : GA D V₀) (n : flagN dV) : ℂ :=
  Th n.1 h * f (n.1 * dV.emb0 h) * star (psiFlag ψ dV n.1)
def fjSrcKer (μ : Measure (GA D V₀)) (𝓕 : Set (GA D V₀)) (ν : Measure (flagN dV)) (𝓝 : Set (flagN dV))
    (Th : GA D V → GA D V₀ → ℂ) (f : GA D V → ℂ) : ℂ :=
  ∫ h in 𝓕, ∫ n in 𝓝, fjSrcKerFun ψ dV Th f h n ∂ν ∂μ
variable (ζ' : Fin L'.rank → D.host.E) (omz : Om V₀ L')
def fjSrcFun (φ : GA D V₀ → ℂ) (f : GA D V → ℂ) (Φ₀ : WO V₀ L' → ℂ) (h : GA D V₀) (n : flagN dV) : ℂ :=
  φ h * f (n.1 * dV.emb0 h) * star (thetaJS ψ dV ζ' omz Φ₀ n.1 h) * star (psiFlag ψ dV n.1)
def fjSrc (μ : Measure (GA D V₀)) (𝓕 : Set (GA D V₀)) (ν : Measure (flagN dV)) (𝓝 : Set (flagN dV))
    (φ : GA D V₀ → ℂ) (f : GA D V → ℂ) (Φ₀ : WO V₀ L' → ℂ) : ℂ :=
  ∫ h in 𝓕, ∫ n in 𝓝, fjSrcFun ψ dV ζ' omz φ f Φ₀ h n ∂ν ∂μ
end FJS
def thPair {m n : ℕ} (μ : Measure (Mx D m n)) (𝓕 : Set (Mx D m n)) (f f' : Mx D m n → ℂ) : ℂ :=
  ∫ w in 𝓕, f w * star (f' w) ∂μ
def contractT {T A B : HSp D} (o : OrthDec T A B) (S : HSp D) (μ : Measure (WO S B)) (𝓕 : Set (WO S B)) (F : WO S T → ℂ)
    (Φ₀ : WO S B → ℂ) : WO S A → ℂ :=
  fun w => thPair μ 𝓕 (fun v => F ((o.resT S).symm (w, v))) Φ₀
def contractS {S A B : HSp D} (o : OrthDec S A B) (T : HSp D) (μ : Measure (WO B T)) (𝓕 : Set (WO B T)) (F : WO S T → ℂ)
    (Φ₀ : WO B T → ℂ) : WO A T → ℂ :=
  fun w => thPair μ 𝓕 (fun v => F ((o.resS T).symm (w, v))) Φ₀
section Flat
variable (ψ : AddChar (AF D.host.F) ℂ) {V V₀ W W₀ : HSp D} {ρ σ : ℕ} (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ σ)
  (μS : Measure (Mx D W.rank ρ)) (𝓕S : Set (Mx D W.rank ρ)) (μT : Measure (Mx D σ V₀.rank)) (𝓕T : Set (Mx D σ V₀.rank))
def evalAt (Ψ : WO V W → ℂ) (x : Mx D W.rank ρ) (y : Mx D V₀.rank σ) : WO V₀ W₀ → ℂ :=
  dW.mixT V₀ ψ μT 𝓕T (dV.mixS W ψ μS 𝓕S Ψ x) y
def flatFun (x : Mx D W.rank ρ) (y : Mx D V₀.rank σ) (Ψ : WO V W → ℂ) (w : WO V₀ W₀) (u : UX D ρ) : ℂ :=
  star (psiUni ψ u.1) * evalAt ψ dV dW μS 𝓕S μT 𝓕T Ψ (x ⬝ u.1.1) y w
def flatAt (νU : Measure (UX D ρ)) (x : Mx D W.rank ρ) (y : Mx D V₀.rank σ) (Ψ : WO V W → ℂ) : WO V₀ W₀ → ℂ :=
  fun w => ∫ u, flatFun ψ dV dW μS 𝓕S μT 𝓕T x y Ψ w u ∂νU
end Flat
section FlatBes
variable (ψ : AddChar (AF D.host.F) ℂ) {V V₀ W W₀ A L : HSp D} {ρ : ℕ} (dV : HypDec V V₀ ρ) (o : OrthDec V₀ A L)
  (ζ : Fin L.rank → D.host.E) (dW : HypDec W W₀ ρ)
  (μS : Measure (Mx D W.rank ρ)) (𝓕S : Set (Mx D W.rank ρ)) (μT : Measure (Mx D ρ V₀.rank)) (𝓕T : Set (Mx D ρ V₀.rank))
def flat (νU : Measure (UX D ρ)) (Ψ : WO V W → ℂ) : WO V₀ W₀ → ℂ :=
  flatAt ψ dV dW μS 𝓕S μT 𝓕T νU (xZero dW) (yZero V₀ ρ (vecB o ζ)) Ψ
def evalZero (Ψ : WO V W → ℂ) : WO V₀ W₀ → ℂ :=
  evalAt ψ dV dW μS 𝓕S μT 𝓕T Ψ (xZero dW) (yZero V₀ ρ (vecB o ζ))
end FlatBes
section FlatFJ
variable (ψ : AddChar (AF D.host.F) ℂ) {V V₀ W W₂ W₁ L' : HSp D} {σ : ℕ} (dV : HypDec V V₀ (σ + 1)) (dW : HypDec W W₂ σ)
  (o' : OrthDec W₂ W₁ L') (ζ' : Fin L'.rank → D.host.E)
  (μS : Measure (Mx D W.rank (σ + 1))) (𝓕S : Set (Mx D W.rank (σ + 1)))
  (μT : Measure (Mx D σ V₀.rank)) (𝓕T : Set (Mx D σ V₀.rank))
def flatLast (νU : Measure (UX D (σ + 1))) (Ψ : WO V W → ℂ) : WO V₀ W₂ → ℂ :=
  flatAt ψ dV dW μS 𝓕S μT 𝓕T νU (xLast dW (vecB o' ζ')) 0 Ψ
variable (μL : Measure (WO V₀ L')) (𝓕L : Set (WO V₀ L'))
def flatPairFun (Ψ : WO V W → ℂ) (Φ₀ : WO V₀ L' → ℂ) (w : WO V₀ W₁) (u : UX D (σ + 1)) : ℂ :=
  star (psiUni ψ u.1) *
    contractT o' V₀ μL 𝓕L (evalAt ψ dV dW μS 𝓕S μT 𝓕T Ψ (xLast dW (vecB o' ζ') ⬝ u.1.1) 0) Φ₀ w
def flatPair (νU : Measure (UX D (σ + 1))) (Ψ : WO V W → ℂ) (Φ₀ : WO V₀ L' → ℂ) : WO V₀ W₁ → ℂ :=
  fun w => ∫ u, flatPairFun ψ dV dW o' ζ' μS 𝓕S μT 𝓕T μL 𝓕L Ψ Φ₀ w u ∂νU
def stabLast : Subgroup (GA D W) := fixer W (xLast dW (vecB o' ζ'))
end FlatFJ
theorem psiE_zero (ψ : AddChar (AF D.host.F) ℂ) : psiE ψ 0 = 1 := by rw [psiE, map_zero, AddChar.map_zero_eq_one]
theorem upSum_one (ρ : ℕ) : upSum (1 : Mx D ρ ρ) = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    split_ifs with h
    · exact Matrix.one_apply_ne fun e => by rw [e] at h; omega
    · rfl
section Values
variable (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (z : Fin S₀.rank → D.host.E)
theorem blockX_of_fix {g : GA D S} (hg : g ∈ stabX d) : blockX d g = 1 := by
  rw [blockX, mem_fixer.1 hg, d.pX_jX]
theorem coefX_nB (b : Mx D ρ S₀.rank) : coefX d z (d.nB b) = b *ᵥ ratV z := by
  rw [coefX, d.nB_j0, Matrix.mul_add, d.pX_j0, zero_add, cancel₂ d.pX_jX, Matrix.one_mul]
theorem psiBes_nB (θ : D.host.E) (b : Mx D ρ S₀.rank) :
    psiBes ψ d θ z (d.nB b) = psiE ψ (incA D θ * ell D ρ ⬝ᵥ b *ᵥ ratV z) := by
  rw [psiBes, simpleSum, coefX_nB, blockX_of_fix d (d.nB_jX b), upSum_one, zero_add]
end Values
theorem heisO_zero (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (f : WO S T → ℂ) : heisO ψ S T 0 f = f := by
  funext w
  rw [heisO, symplOH_zero_right, AddChar.map_zero_eq_one, one_mul, add_zero]
section JacTVal
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)
end JacTVal
section Line
variable {S₀ A L T T₀ : HSp D} {ρ : ℕ} (o : OrthDec S₀ A L) (d : HypDec T T₀ ρ)
end Line
section JacSVal
variable (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (T : HSp D) (x : Mx D T.rank ρ)
theorem ptS_nB_mul_nC (b : Mx D ρ S₀.rank) (c : skewA D ρ) : ptS d T x (d.nB b * d.nC c) = x ⬝ b := by
  rw [ptS, mt_mul, Matrix.mul_assoc, Matrix.mul_assoc, d.nC_j0, d.nB_j0, d.extX_apply, Matrix.mul_assoc, Matrix.mul_add,
    d.pX_j0, zero_add, cancel₂ d.pX_jX, Matrix.one_mul]
theorem cenS_nC (c : skewA D ρ) : cenS d T x (d.nC c) = d.qS T c x := by
  rw [cenS, d.extX_nC, GlobalTheory.OrientedHeis.symplOH_add_right, GlobalTheory.OrientedHeis.symplOH_self, zero_add, HypDec.qS]
end JacSVal
def IsLineVec (L : HSp D) (ζ : Fin L.rank → D.host.E) : Prop := L.rank = 1 ∧ star ζ ⬝ᵥ L.gram *ᵥ ζ ≠ 0
section Compare
variable {V V₀ A L : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (o : OrthDec V₀ A L) {ζ : Fin L.rank → D.host.E}
theorem qX_e : d.qX * d.e = 1 := d.e'e
theorem isIsoSub_e : IsIsoSub V d.e :=
  ⟨Matrix.mulVec_injective_iff.1 fun x y h => by
    have := congrArg (d.qX *ᵥ ·) h
    simpa only [Matrix.mulVec_mulVec, qX_e, Matrix.one_mulVec] using this, d.ee⟩
def toBesDat (hζ : IsLineVec L ζ) {θ : D.host.E} (hθ : θ ≠ 0) (ι : A.V →ₗ[D.host.E] V.V)
    (hι : frameMat V A ι = d.i₀ * o.iA) : BesDat A V ι where
  ρ := ρ
  codim := by have := d.rank_add; have := o.rank_add; have := hζ.1; omega
  e := d.e
  e_iso := isIsoSub_e d
  e_perp := by
    rw [cT_sig, hι, conjTranspose_mul, Matrix.mul_assoc o.iAᴴ, Matrix.mul_assoc o.iAᴴ, d.i₀e, Matrix.mul_zero]
  z := d.i₀ *ᵥ vecB o ζ
  z_perpA := by
    change (_ : Matrix _ _ D.host.E) *ᵥ _ = 0
    rw [cT_sig, hι, conjTranspose_mul, vecB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc o.iAᴴ,
      Matrix.mul_assoc o.iAᴴ, d.iso, o.orth', Matrix.zero_mulVec]
  z_perpE := by
    change (_ : Matrix _ _ D.host.E) *ᵥ _ = 0
    have h := congrArg conjTranspose d.i₀e
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, gram_conjTranspose, conjTranspose_zero,
      ← Matrix.mul_assoc] at h
    rw [cT_sig, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  z_ne := by
    have h : ∀ x : Fin V.rank → D.host.E,
        Formalism.UG.hform (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram x x = star x ⬝ᵥ V.gram *ᵥ x := fun x => by
      simp only [Formalism.UG.hform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rfl
    rw [h, vecB, Matrix.mulVec_mulVec, Matrix.star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      conjTranspose_mul, Matrix.mul_assoc o.iBᴴ, Matrix.mul_assoc o.iBᴴ, ← Matrix.mul_assoc _ d.i₀, d.iso,
      ← Matrix.mul_assoc, o.isoB]
    exact hζ.2
  c _ := θ
  c_ne _ := hθ
  y := 1
variable (ψ : AddChar (AF D.host.F) ℂ) (hζ : IsLineVec L ζ) {θ : D.host.E} (hθ : θ ≠ 0) (ι : A.V →ₗ[D.host.E] V.V)
  (hι : frameMat V A ι = d.i₀ * o.iA)
end Compare
section Struct
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
variable (ψ : AddChar (AF D.host.F) ℂ)
end Struct
example (D : D7) : IsLineVec (diagSp D 1 ![true] 0 1) (fun _ => 1) := by
  refine ⟨rfl, ?_⟩
  rw [diagSp_gram]
  change ∑ i : Fin 1, star (1 : D.host.E) * ∑ j : Fin 1, Matrix.diagonal (fun i => Examples₂.sgn (![true] i)) i j * 1 ≠ 0
  simp [Examples₂.sgn]
example (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} (d : HypDec S S₀ 0) (θ z n) : psiBes ψ d θ z n = 1 := by
  rw [psiBes, simpleSum, upSum, dotProduct, Finset.sum_of_isEmpty, Finset.sum_of_isEmpty, add_zero, mul_zero, psiE_zero]
example (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} (d : HypDec S S₀ 1) (z) (b : Mx D 1 S₀.rank) :
    psiBes ψ d 1 z (d.nB b) = psiE ψ ((b *ᵥ ratV z) 0) := by
  rw [psiBes_nB, map_one, one_mul, dotProduct, Fin.sum_univ_one, show ell D 1 0 = 1 from rfl, one_mul]
example (T : Mx D 2 2) : upSum T = T 0 1 := by simp [upSum, Fin.sum_univ_two]
example (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (T : HSp D) (x : Mx D T.rank ρ)
    (c : skewA D ρ) (f : WO S₀ T → ℂ) : jacS ψ d T x (d.nC c) f = ψ (d.qS T c x) • f := by
  have h := ptS_nB_mul_nC d T x 0 c
  rw [d.nB_zero, one_mul, Matrix.mul_zero] at h
  rw [jacS, h, cenS_nC, heisO_zero]
end GlobalTheory.MixPer
end


