-- Prove2me | Definitions.hex_f6.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ContinuousResTSymm
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ContinuousResTSymm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:59:06.107536+00:00
-- url     : https://prove2.me/theorems/f655ccc3-f1a1-5f79-8ef3-8ea9823ff541
-- title:
--   Continuous Res TSymm
-- statement:
--   Definitions and structural lemmas for Continuous Res TSymm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ContinuousResTSymm.lean

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
import Theorems.hex_1e.hex_36.Thm_GlobalTheory_MixModel_gram_conjTranspose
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
theorem cancel₂ {k l m n : ℕ} {a : Mx D k l} {b : Mx D l m} {c : Mx D k m} (h : a ⬝ b = c) (x : Mx D m n) :
    a ⬝ (b ⬝ x) = c ⬝ x := by
  rw [← h, Matrix.mul_assoc]
theorem cancel₃ {j k l m n : ℕ} {a : Mx D j k} {b : Mx D k l} {c : Mx D l m} {e : Mx D j m} (h : a ⬝ (b ⬝ c) = e)
    (x : Mx D m n) : a ⬝ (b ⬝ (c ⬝ x)) = e ⬝ x := by
  rw [← h, Matrix.mul_assoc, Matrix.mul_assoc]
theorem gram_swap (S : HSp D) {k l : ℕ} {a : Mx D S.rank k} {b : Mx D S.rank l} {c : Mx D k l}
    (h : adj a ⬝ (gA S ⬝ b) = c) : adj b ⬝ (gA S ⬝ a) = adj c := by
  rw [← h, adj_mul, adj_mul, adj_adj, adj_gA, Matrix.mul_assoc]
theorem gram_rat (S : HSp D) {k l : ℕ} {a : Matrix (Fin S.rank) (Fin k) D.host.E} {b : Matrix (Fin S.rank) (Fin l) D.host.E}
    {c : Matrix (Fin k) (Fin l) D.host.E} (h : aᴴ * S.gram * b = c) : adj (rat a) ⬝ (gA S ⬝ rat b) = rat c := by
  rw [← h, rat_mul, rat_mul, rat_conjTranspose, Matrix.mul_assoc]; rfl
structure OrthDec (S A B : HSp D) where

  iA : Matrix (Fin S.rank) (Fin A.rank) D.host.E

  iB : Matrix (Fin S.rank) (Fin B.rank) D.host.E
  isoA : iAᴴ * S.gram * iA = A.gram
  isoB : iBᴴ * S.gram * iB = B.gram
  orth : iBᴴ * S.gram * iA = 0
  rank_add : A.rank + B.rank = S.rank
namespace OrthDec
variable {S A B : HSp D} (d : OrthDec S A B)
theorem orth' : d.iAᴴ * S.gram * d.iB = 0 := by
  have := congrArg Matrix.conjTranspose d.orth
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, gram_conjTranspose, conjTranspose_zero,
    ← Matrix.mul_assoc] at this
def symm : OrthDec S B A where
  iA := d.iB
  iB := d.iA
  isoA := d.isoB
  isoB := d.isoA
  orth := d.orth'
  rank_add := by rw [add_comm, d.rank_add]
def qA : Matrix (Fin A.rank) (Fin S.rank) D.host.E := A.gram⁻¹ * (d.iAᴴ * S.gram)
def qB : Matrix (Fin B.rank) (Fin S.rank) D.host.E := B.gram⁻¹ * (d.iBᴴ * S.gram)
def jA : Mx D S.rank A.rank := rat d.iA
def jB : Mx D S.rank B.rank := rat d.iB
def pA : Mx D A.rank S.rank := rat d.qA
def pB : Mx D B.rank S.rank := rat d.qB
theorem qA_iA : d.qA * d.iA = 1 := by
  rw [qA, Matrix.mul_assoc, d.isoA, Matrix.nonsing_inv_mul _ (gram_isUnit_det A)]
theorem qA_iB : d.qA * d.iB = 0 := by rw [qA, Matrix.mul_assoc, d.orth', Matrix.mul_zero]
theorem qB_iB : d.qB * d.iB = 1 := d.symm.qA_iA
theorem qB_iA : d.qB * d.iA = 0 := d.symm.qA_iB
theorem iA_qA_add : d.iA * d.qA + d.iB * d.qB = 1 := by
  have h : fromRows d.qA d.qB * fromCols d.iA d.iB = 1 := by
    rw [fromRows_mul_fromCols, qA_iA, qA_iB, qB_iA, qB_iB, fromBlocks_one]
  rw [← fromCols_mul_fromRows]
  exact (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp [d.rank_add])).1 h
theorem gram_AA : adj d.jA ⬝ (gA S ⬝ d.jA) = gA A := gram_rat S d.isoA
theorem gram_BB : adj d.jB ⬝ (gA S ⬝ d.jB) = gA B := gram_rat S d.isoB
theorem gram_BA : adj d.jB ⬝ (gA S ⬝ d.jA) = 0 := (gram_rat S d.orth).trans rat_zero
@[simp] theorem pA_jA : d.pA ⬝ d.jA = 1 := by rw [pA, jA, ← rat_mul, qA_iA, rat_one]
@[simp] theorem pA_jB : d.pA ⬝ d.jB = 0 := by rw [pA, jB, ← rat_mul, qA_iB, rat_zero]
@[simp] theorem pB_jB : d.pB ⬝ d.jB = 1 := d.symm.pA_jA
@[simp] theorem pB_jA : d.pB ⬝ d.jA = 0 := d.symm.pA_jB
theorem sum_eq_one : d.jA ⬝ d.pA + d.jB ⬝ d.pB = 1 := by
  rw [jA, jB, pA, pB, ← rat_mul, ← rat_mul, ← rat_add, iA_qA_add, rat_one]
theorem gram_images {I : Mx D S.rank A.rank} {J : Mx D S.rank B.rank} (hI : adj I ⬝ (gA S ⬝ I) = gA A)
    (hJ : adj J ⬝ (gA S ⬝ J) = gA B) (hJI : adj J ⬝ (gA S ⬝ I) = 0) :
    adj (I ⬝ d.pA + J ⬝ d.pB) ⬝ (gA S ⬝ (I ⬝ d.pA + J ⬝ d.pB)) =
      adj d.pA ⬝ (gA A ⬝ d.pA) + adj d.pB ⬝ (gA B ⬝ d.pB) := by
  have hIJ := gram_swap S hJI
  simp only [adj_add, adj_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, cancel₃ hI, cancel₃ hJ, cancel₃ hJI,
    cancel₃ hIJ, adj_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
theorem gA_eq : gA S = adj d.pA ⬝ (gA A ⬝ d.pA) + adj d.pB ⬝ (gA B ⬝ d.pB) := by
  rw [← d.gram_images d.gram_AA d.gram_BB d.gram_BA, sum_eq_one, adj_one, Matrix.one_mul, Matrix.mul_one]
def emb : GA D A × GA D B →* GA D S where
  toFun p := ofMat S (d.jA ⬝ mt A p.1 ⬝ d.pA + d.jB ⬝ mt B p.2 ⬝ d.pB) (by
    refine (d.gram_images ?_ ?_ ?_).trans d.gA_eq.symm
    · rw [adj_mul, Matrix.mul_assoc, cancel₃ d.gram_AA, mt_unitary]
    · rw [adj_mul, Matrix.mul_assoc, cancel₃ d.gram_BB, mt_unitary]
    · rw [adj_mul, Matrix.mul_assoc, cancel₃ d.gram_BA, Matrix.zero_mul, Matrix.mul_zero])
  map_one' := mt_injective S (by
    rw [mt_ofMat, Prod.fst_one, Prod.snd_one, mt_one, mt_one, mt_one, Matrix.mul_one, Matrix.mul_one, sum_eq_one])
  map_mul' p q := mt_injective S (by
    simp only [mt_mul, mt_ofMat, Prod.fst_mul, Prod.snd_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
      cancel₂ d.pA_jA, cancel₂ d.pA_jB, cancel₂ d.pB_jA, cancel₂ d.pB_jB, Matrix.one_mul, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add])
def resS (T : HSp D) : WO S T ≃+ WO A T × WO B T where
  toFun x := (x ⬝ d.jA, x ⬝ d.jB)
  invFun p := p.1 ⬝ d.pA + p.2 ⬝ d.pB
  left_inv x := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_add, sum_eq_one, Matrix.mul_one]
  right_inv p := by
    simp only [Matrix.add_mul, Matrix.mul_assoc, pA_jA, pA_jB, pB_jA, pB_jB, Matrix.mul_one, Matrix.mul_zero, add_zero,
      zero_add]
  map_add' x y := Prod.ext (Matrix.add_mul _ _ _) (Matrix.add_mul _ _ _)
def boxS (T : HSp D) (fA : WO A T → ℂ) (fB : WO B T → ℂ) : WO S T → ℂ :=
  fun w => fA (d.resS T w).1 * fB (d.resS T w).2
end OrthDec
namespace OrthDec
variable {T A B : HSp D} (d : OrthDec T A B)
def resT (S : HSp D) : WO S T ≃+ WO S A × WO S B where
  toFun x := (d.pA ⬝ x, d.pB ⬝ x)
  invFun p := d.jA ⬝ p.1 + d.jB ⬝ p.2
  left_inv x := by
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.add_mul, sum_eq_one, Matrix.one_mul]
  right_inv p := by
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, pA_jA, pA_jB, pB_jA, pB_jB, Matrix.one_mul, Matrix.zero_mul,
      add_zero, zero_add]
  map_add' x y := Prod.ext (Matrix.mul_add _ _ _) (Matrix.mul_add _ _ _)
def boxT (S : HSp D) (fA : WO S A → ℂ) (fB : WO S B → ℂ) : WO S T → ℂ :=
  fun w => fA (d.resT S w).1 * fB (d.resT S w).2
end OrthDec
end GlobalTheory.MixModel
end


