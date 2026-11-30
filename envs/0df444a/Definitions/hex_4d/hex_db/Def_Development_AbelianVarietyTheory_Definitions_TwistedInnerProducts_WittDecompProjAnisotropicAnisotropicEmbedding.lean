-- Prove2me | Definitions.hex_4d.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompProjAnisotropicAnisotropicEmbedding
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompProjAnisotropicAnisotropicEmbedding
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:02:51.389134+00:00
-- url     : https://prove2.me/theorems/4ddb45ca-7c9b-5d55-8be5-c11ee29bb3f5
-- title:
--   Witt Decomp Proj Anisotropic Anisotropic Embedding
-- statement:
--   Definitions and structural lemmas for Witt Decomp Proj Anisotropic Anisotropic Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/WittDecompProjAnisotropicAnisotropicEmbedding.lean

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_f6.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ContinuousResTSymm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_7a.hex_ff.Thm_GlobalTheory_MixModel_half_smul_add
import Theorems.hex_f4.hex_4a.Thm_GlobalTheory_MixModel_mt_injective
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_a6.hex_e7.Thm_GlobalTheory_MixModel_mt_unitary
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_5d.hex_be.Thm_GlobalTheory_MixModel_rat_conjTranspose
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MixModel
variable {D : D7}
def skewA (D : D7) (ρ : ℕ) : AddSubgroup (Mx D ρ ρ) where
  carrier := {c | adj c = -c}
  zero_mem' := adj_zero.trans neg_zero.symm
  add_mem' := fun {a b} ha hb => by
    change adj (a + b) = _
    rw [adj_add, ha, hb, neg_add]
  neg_mem' := fun {a} ha => by
    change adj (-a) = _
    rw [adj_neg, ha]
theorem mem_skewA {ρ : ℕ} {c : Mx D ρ ρ} : c ∈ skewA D ρ ↔ adj c = -c := Iff.rfl
def plus (S₀ : HSp D) {ρ : ℕ} (b : Mx D ρ S₀.rank) : Mx D S₀.rank ρ := giA S₀ ⬝ adj b
section Plus
variable (S₀ : HSp D) {ρ : ℕ}
theorem adj_plus (b : Mx D ρ S₀.rank) : adj (plus S₀ b) = b ⬝ giA S₀ := by rw [plus, adj_mul, adj_adj, adj_giA]
theorem gA_plus (b : Mx D ρ S₀.rank) : gA S₀ ⬝ plus S₀ b = adj b := gA_giA_cancel S₀ _
theorem adj_mul_plus (b b' : Mx D ρ S₀.rank) : adj (b ⬝ plus S₀ b') = b' ⬝ plus S₀ b := by
  rw [adj_mul, adj_plus, Matrix.mul_assoc]; rfl
def cComm (b₁ b₂ : Mx D ρ S₀.rank) : skewA D ρ :=
  ⟨half D • (b₂ ⬝ plus S₀ b₁ - b₁ ⬝ plus S₀ b₂), by
    rw [mem_skewA, adj_smul, cA_half, adj_sub, adj_mul_plus, adj_mul_plus, ← smul_neg, neg_sub]⟩
end Plus
def skewConj {ρ : ℕ} (a : Mx D ρ ρ) (c : skewA D ρ) : skewA D ρ :=
  ⟨a ⬝ c.1 ⬝ adj a, by
    rw [mem_skewA, adj_mul, adj_mul, adj_adj, mem_skewA.1 c.2, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩
structure HypDec (S S₀ : HSp D) (ρ : ℕ) where

  e : Matrix (Fin S.rank) (Fin ρ) D.host.E

  e' : Matrix (Fin S.rank) (Fin ρ) D.host.E

  i₀ : Matrix (Fin S.rank) (Fin S₀.rank) D.host.E
  ee : eᴴ * S.gram * e = 0
  e'e' : e'ᴴ * S.gram * e' = 0
  e'e : e'ᴴ * S.gram * e = 1
  iso : i₀ᴴ * S.gram * i₀ = S₀.gram
  i₀e : i₀ᴴ * S.gram * e = 0
  i₀e' : i₀ᴴ * S.gram * e' = 0
  rank_add : S₀.rank + 2 * ρ = S.rank
namespace HypDec
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
def qX : Matrix (Fin ρ) (Fin S.rank) D.host.E := d.e'ᴴ * S.gram
def qY : Matrix (Fin ρ) (Fin S.rank) D.host.E := d.eᴴ * S.gram
def q0 : Matrix (Fin S₀.rank) (Fin S.rank) D.host.E := S₀.gram⁻¹ * (d.i₀ᴴ * S.gram)
def jX : Mx D S.rank ρ := rat d.e
def jY : Mx D S.rank ρ := rat d.e'
def j0 : Mx D S.rank S₀.rank := rat d.i₀
def pX : Mx D ρ S.rank := rat d.qX
def pY : Mx D ρ S.rank := rat d.qY
def p0 : Mx D S₀.rank S.rank := rat d.q0
theorem pX_eq : d.pX = adj d.jY ⬝ gA S := by rw [pX, qX, rat_mul, rat_conjTranspose]; rfl
theorem pY_eq : d.pY = adj d.jX ⬝ gA S := by rw [pY, qY, rat_mul, rat_conjTranspose]; rfl
theorem p0_eq : d.p0 = giA S₀ ⬝ (adj d.j0 ⬝ gA S) := by rw [p0, q0, rat_mul, rat_mul, rat_conjTranspose]; rfl
theorem gram_XX : adj d.jX ⬝ (gA S ⬝ d.jX) = 0 := (gram_rat S d.ee).trans rat_zero
theorem gram_YY : adj d.jY ⬝ (gA S ⬝ d.jY) = 0 := (gram_rat S d.e'e').trans rat_zero
theorem gram_YX : adj d.jY ⬝ (gA S ⬝ d.jX) = 1 := (gram_rat S d.e'e).trans rat_one
theorem gram_XY : adj d.jX ⬝ (gA S ⬝ d.jY) = 1 := (gram_swap S d.gram_YX).trans adj_one
theorem gram_00 : adj d.j0 ⬝ (gA S ⬝ d.j0) = gA S₀ := gram_rat S d.iso
theorem gram_0X : adj d.j0 ⬝ (gA S ⬝ d.jX) = 0 := (gram_rat S d.i₀e).trans rat_zero
theorem gram_0Y : adj d.j0 ⬝ (gA S ⬝ d.jY) = 0 := (gram_rat S d.i₀e').trans rat_zero
theorem wittDecomp_gram_X_anisotropic : adj d.jX ⬝ (gA S ⬝ d.j0) = 0 := (gram_swap S d.gram_0X).trans adj_zero
theorem gramR_Y0_eq_TI : adj d.jY ⬝ (gA S ⬝ d.j0) = 0 := (gram_swap S d.gram_0Y).trans adj_zero
@[simp] theorem pX_jX : d.pX ⬝ d.jX = 1 := by rw [pX_eq, Matrix.mul_assoc, gram_YX]
@[simp] theorem pX_j0 : d.pX ⬝ d.j0 = 0 := by rw [pX_eq, Matrix.mul_assoc, gramR_Y0_eq_TI]
@[simp] theorem pX_jY : d.pX ⬝ d.jY = 0 := by rw [pX_eq, Matrix.mul_assoc, gram_YY]
@[simp] theorem pY_jX : d.pY ⬝ d.jX = 0 := by rw [pY_eq, Matrix.mul_assoc, gram_XX]
@[simp] theorem pY_j0 : d.pY ⬝ d.j0 = 0 := by rw [pY_eq, Matrix.mul_assoc, wittDecomp_gram_X_anisotropic]
@[simp] theorem pY_jY : d.pY ⬝ d.jY = 1 := by rw [pY_eq, Matrix.mul_assoc, gram_XY]
@[simp] theorem p0_jX : d.p0 ⬝ d.jX = 0 := by
  rw [p0_eq, Matrix.mul_assoc, Matrix.mul_assoc, gram_0X, Matrix.mul_zero]
@[simp] theorem p0_j0 : d.p0 ⬝ d.j0 = 1 := by
  rw [p0_eq, Matrix.mul_assoc, Matrix.mul_assoc, gram_00, giA_mul_gA]
@[simp] theorem p0_jY : d.p0 ⬝ d.jY = 0 := by
  rw [p0_eq, Matrix.mul_assoc, Matrix.mul_assoc, gram_0Y, Matrix.mul_zero]
theorem sum_eq_one : d.jX ⬝ d.pX + d.j0 ⬝ d.p0 + d.jY ⬝ d.pY = 1 := by
  have h : fromRows (fromRows d.pX d.p0) d.pY * fromCols (fromCols d.jX d.j0) d.jY = 1 := by
    rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromRows_mul, mul_fromCols, pX_jX, pX_j0, pX_jY, pY_jX, pY_j0,
      pY_jY, p0_jX, p0_j0, p0_jY, fromBlocks_one, fromRows_zero, fromCols_zero, fromBlocks_one]
  rw [← fromCols_mul_fromRows, ← fromCols_mul_fromRows]
  exact (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp [← d.rank_add]; ring)).1 h
theorem mat_ext {k : ℕ} {x y : Mx D k S.rank} (hX : x ⬝ d.jX = y ⬝ d.jX) (h0 : x ⬝ d.j0 = y ⬝ d.j0)
    (hY : x ⬝ d.jY = y ⬝ d.jY) : x = y := by
  rw [← Matrix.mul_one x, ← Matrix.mul_one y, ← d.sum_eq_one]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, hX, h0, hY]
theorem ga_ext {g h : GA D S} (hX : mt S g ⬝ d.jX = mt S h ⬝ d.jX) (h0 : mt S g ⬝ d.j0 = mt S h ⬝ d.j0)
    (hY : mt S g ⬝ d.jY = mt S h ⬝ d.jY) : g = h := mt_injective S (d.mat_ext hX h0 hY)
structure Images (S S₀ : HSp D) {ρ : ℕ} (E : Mx D S.rank ρ) (I : Mx D S.rank S₀.rank) (E' : Mx D S.rank ρ) : Prop where
  XX : adj E ⬝ (gA S ⬝ E) = 0
  YY : adj E' ⬝ (gA S ⬝ E') = 0
  YX : adj E' ⬝ (gA S ⬝ E) = 1
  OO : adj I ⬝ (gA S ⬝ I) = gA S₀
  OX : adj I ⬝ (gA S ⬝ E) = 0
  OY : adj I ⬝ (gA S ⬝ E') = 0
theorem images_self : Images S S₀ d.jX d.j0 d.jY :=
  ⟨d.gram_XX, d.gram_YY, d.gram_YX, d.gram_00, d.gram_0X, d.gram_0Y⟩
theorem gram_images {E : Mx D S.rank ρ} {I : Mx D S.rank S₀.rank} {E' : Mx D S.rank ρ} (h : Images S S₀ E I E') :
    adj (E ⬝ d.pX + I ⬝ d.p0 + E' ⬝ d.pY) ⬝ (gA S ⬝ (E ⬝ d.pX + I ⬝ d.p0 + E' ⬝ d.pY)) =
      adj d.pY ⬝ d.pX + adj d.p0 ⬝ (gA S₀ ⬝ d.p0) + adj d.pX ⬝ d.pY := by
  have h1 := gram_swap S h.YX
  have h2 := gram_swap S h.OX
  have h3 := gram_swap S h.OY
  simp only [adj_add, adj_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, cancel₃ h.XX, cancel₃ h.YY,
    cancel₃ h.YX, cancel₃ h.OO, cancel₃ h.OX, cancel₃ h.OY, cancel₃ h1, cancel₃ h2, cancel₃ h3, adj_zero, adj_one,
    Matrix.zero_mul, Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add]
theorem gA_eq : gA S = adj d.pY ⬝ d.pX + adj d.p0 ⬝ (gA S₀ ⬝ d.p0) + adj d.pX ⬝ d.pY := by
  rw [← d.gram_images d.images_self, sum_eq_one, adj_one, Matrix.one_mul, Matrix.mul_one]
def ofImages (E : Mx D S.rank ρ) (I : Mx D S.rank S₀.rank) (E' : Mx D S.rank ρ) (h : Images S S₀ E I E') : GA D S :=
  ofMat S (E ⬝ d.pX + I ⬝ d.p0 + E' ⬝ d.pY) ((d.gram_images h).trans d.gA_eq.symm)
section Images
variable {E : Mx D S.rank ρ} {I : Mx D S.rank S₀.rank} {E' : Mx D S.rank ρ} (h : Images S S₀ E I E')
theorem mt_ofImages : mt S (d.ofImages E I E' h) = E ⬝ d.pX + I ⬝ d.p0 + E' ⬝ d.pY := rfl
theorem ofImages_jX : mt S (d.ofImages E I E' h) ⬝ d.jX = E := by
  simp only [mt_ofImages, Matrix.add_mul, Matrix.mul_assoc, pX_jX, p0_jX, pY_jX, Matrix.mul_one, Matrix.mul_zero,
    add_zero]
theorem wittDecomp_ofImages_inclAnisotropic : mt S (d.ofImages E I E' h) ⬝ d.j0 = I := by
  simp only [mt_ofImages, Matrix.add_mul, Matrix.mul_assoc, pX_j0, p0_j0, pY_j0, Matrix.mul_one, Matrix.mul_zero,
    add_zero, zero_add]
theorem ofImages_jY : mt S (d.ofImages E I E' h) ⬝ d.jY = E' := by
  simp only [mt_ofImages, Matrix.add_mul, Matrix.mul_assoc, pX_jY, p0_jY, pY_jY, Matrix.mul_one, Matrix.mul_zero,
    add_zero, zero_add]
end Images
theorem images_levi (a : GL (Fin ρ) (AE D)) : Images S S₀ (d.jX ⬝ a.1) d.j0 (d.jY ⬝ adj (a⁻¹).1) where
  XX := by rw [adj_mul, Matrix.mul_assoc, cancel₃ d.gram_XX, Matrix.zero_mul, Matrix.mul_zero]
  YY := by rw [adj_mul, Matrix.mul_assoc, cancel₃ d.gram_YY, Matrix.zero_mul, Matrix.mul_zero]
  YX := by rw [adj_mul, Matrix.mul_assoc, cancel₃ d.gram_YX, Matrix.one_mul, adj_adj, Units.inv_mul]
  OO := d.gram_00
  OX := by rw [cancel₃ d.gram_0X, Matrix.zero_mul]
  OY := by rw [cancel₃ d.gram_0Y, Matrix.zero_mul]
def levi : GL (Fin ρ) (AE D) →* GA D S where
  toFun a := d.ofImages _ _ _ (d.images_levi a)
  map_one' := d.ga_ext (by rw [ofImages_jX, Units.val_one, Matrix.mul_one, mt_one, Matrix.one_mul])
    (by rw [wittDecomp_ofImages_inclAnisotropic, mt_one, Matrix.one_mul])
    (by rw [ofImages_jY, inv_one, Units.val_one, adj_one, Matrix.mul_one, mt_one, Matrix.one_mul])
  map_mul' a b := d.ga_ext
    (by rw [mt_mul, Matrix.mul_assoc, ofImages_jX, ofImages_jX, cancel₂ (d.ofImages_jX _), Units.val_mul,
      Matrix.mul_assoc])
    (by rw [mt_mul, Matrix.mul_assoc, wittDecomp_ofImages_inclAnisotropic, wittDecomp_ofImages_inclAnisotropic, wittDecomp_ofImages_inclAnisotropic])
    (by rw [mt_mul, Matrix.mul_assoc, ofImages_jY, ofImages_jY, cancel₂ (d.ofImages_jY _), _root_.mul_inv_rev,
      Units.val_mul, adj_mul, Matrix.mul_assoc])
section Levi
variable (a : GL (Fin ρ) (AE D))
end Levi
theorem wittDecomp_frameImages_anisotropicEmbedding (g : GA D S₀) : Images S S₀ d.jX (d.j0 ⬝ mt S₀ g) d.jY where
  XX := d.gram_XX
  YY := d.gram_YY
  YX := d.gram_YX
  OO := by rw [adj_mul, Matrix.mul_assoc, cancel₃ d.gram_00, mt_unitary]
  OX := by rw [adj_mul, Matrix.mul_assoc, d.gram_0X, Matrix.mul_zero]
  OY := by rw [adj_mul, Matrix.mul_assoc, d.gram_0Y, Matrix.mul_zero]
def emb0 : GA D S₀ →* GA D S where
  toFun g := d.ofImages _ _ _ (d.wittDecomp_frameImages_anisotropicEmbedding g)
  map_one' := d.ga_ext (by rw [ofImages_jX, mt_one, Matrix.one_mul])
    (by rw [wittDecomp_ofImages_inclAnisotropic, mt_one, mt_one, Matrix.one_mul, Matrix.mul_one])
    (by rw [ofImages_jY, mt_one, Matrix.one_mul])
  map_mul' a b := d.ga_ext
    (by rw [mt_mul S, Matrix.mul_assoc, ofImages_jX, ofImages_jX, ofImages_jX])
    (by rw [mt_mul S, Matrix.mul_assoc, wittDecomp_ofImages_inclAnisotropic, wittDecomp_ofImages_inclAnisotropic, cancel₂ (d.wittDecomp_ofImages_inclAnisotropic _), mt_mul, Matrix.mul_assoc])
    (by rw [mt_mul S, Matrix.mul_assoc, ofImages_jY, ofImages_jY, ofImages_jY])
section Emb
variable (g : GA D S₀)
end Emb
theorem images_nB (b : Mx D ρ S₀.rank) : Images S S₀ d.jX (d.j0 + d.jX ⬝ b)
    (d.jY - d.j0 ⬝ plus S₀ b - d.jX ⬝ (half D • (b ⬝ plus S₀ b))) := by
  refine ⟨d.gram_XX, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [adj_add, adj_sub, adj_mul d.jX, adj_mul d.j0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, d.gram_XX, d.gram_YY, d.gram_YX, d.gram_XY, d.gram_00, d.gram_0X, d.gram_0Y, d.wittDecomp_gram_X_anisotropic,
      d.gramR_Y0_eq_TI, cancel₃ d.gram_XX, cancel₃ d.gram_YX, cancel₃ d.gram_00, cancel₃ d.gram_0X, cancel₃ d.wittDecomp_gram_X_anisotropic,
      cancel₃ d.gramR_Y0_eq_TI, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, sub_zero, zero_add,
      gA_plus]
  · rw [adj_smul, cA_half, adj_mul_plus, adj_plus, Matrix.mul_assoc]
    have := half_smul_add (b ⬝ plus S₀ b)
    rw [show giA S₀ ⬝ adj b = plus S₀ b from rfl]
    generalize half D • (b ⬝ plus S₀ b) = u at this ⊢
    rw [← this]
    abel
  · abel
def nB (b : Mx D ρ S₀.rank) : GA D S := d.ofImages _ _ _ (d.images_nB b)
theorem images_nC (c : skewA D ρ) : Images S S₀ d.jX d.j0 (d.jY + d.jX ⬝ c.1) := by
  refine ⟨d.gram_XX, ?_, ?_, d.gram_00, d.gram_0X, ?_⟩ <;>
    simp only [adj_add, adj_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, d.gram_XX, d.gram_YY, d.gram_YX,
      d.gram_XY, d.gram_0Y, cancel₃ d.gram_XX, cancel₃ d.gram_YX, cancel₃ d.gram_0X, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, mem_skewA.1 c.2, neg_add_cancel]
def nC (c : skewA D ρ) : GA D S := d.ofImages _ _ _ (d.images_nC c)
section Unip
variable (b : Mx D ρ S₀.rank) (c : skewA D ρ)
end Unip
end HypDec
end GlobalTheory.MixModel
end


