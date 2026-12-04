-- Prove2me | Definitions.hex_32.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QMatInjective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QMatInjective
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T03:10:15.993258+00:00
-- url     : https://prove2.me/theorems/32a56d09-ac21-59f5-978c-b817c2814bd7
-- title:
--   QMat Injective
-- statement:
--   Definitions and structural lemmas for QMat Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QMatInjective.lean

import Mathlib
import Definitions.hex_7e.hex_0d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_OppositeCellIntegration
import Definitions.hex_c6.hex_3d.Def_GroundTheory_AutomorphicForms_DixmierMalliavinHaar
import Definitions.hex_85.hex_17.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinLie
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GroundTheory.Automorphic
open scoped InnerProductSpace Topology ENNReal NNReal ComplexConjugate
namespace GlobalTheory.CompanionTheory.ModP
variable {n a : ℕ}
def jAdj (ε : Fin n → Bool) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun Y := Jm ε * Yᴴ * Jm ε
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r Y := by
    ext i k
    simp [Matrix.conjTranspose_smul]
theorem jAdj_apply (ε : Fin n → Bool) (Y : Matrix (Fin n) (Fin n) ℂ) : jAdj ε Y = Jm ε * Yᴴ * Jm ε := rfl
theorem jAdj_one (ε : Fin n → Bool) : jAdj ε 1 = 1 := by
  simp [jAdj_apply, Jm_mul_self]
theorem jAdj_mul (ε : Fin n → Bool) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    jAdj ε (X * Y) = jAdj ε Y * jAdj ε X := by
  simp only [jAdj_apply, Matrix.conjTranspose_mul]
  calc Jm ε * (Yᴴ * Xᴴ) * Jm ε = Jm ε * Yᴴ * 1 * Xᴴ * Jm ε := by simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = _ := by rw [← Jm_mul_self ε]; simp only [Matrix.mul_assoc]
theorem jAdj_jAdj (ε : Fin n → Bool) (Y : Matrix (Fin n) (Fin n) ℂ) : jAdj ε (jAdj ε Y) = Y := by
  simp only [jAdj_apply, Matrix.conjTranspose_mul, Jm_conjTranspose, Matrix.conjTranspose_conjTranspose]
  calc Jm ε * (Jm ε * (Y * Jm ε)) * Jm ε = (Jm ε * Jm ε) * Y * (Jm ε * Jm ε) := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [Jm_mul_self]; simp
def jPerp (ε : Fin n → Bool) (U : Submodule ℂ (Fin n → ℂ)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {y | ∀ z ∈ U, star z ⬝ᵥ (Jm ε *ᵥ y) = 0}
  add_mem' {y y'} h h' z hz := by
    have e1 := h z hz
    have e2 := h' z hz
    rw [Matrix.mulVec_add, dotProduct_add, e1, e2, add_zero]
  zero_mem' z _ := by simp
  smul_mem' c y h z hz := by
    have e1 := h z hz
    rw [Matrix.mulVec_smul, dotProduct_smul, e1, smul_zero]
def flagChain (ε : Fin n → Bool) (W : Flag n a) (k : Fin (2 * a + 2)) : Submodule ℂ (Fin n → ℂ) :=
  if h : (k : ℕ) ≤ a then W ⟨k, by omega⟩ else jPerp ε (W ⟨2 * a + 1 - k, by omega⟩)
def qAlg (ε : Fin n → Bool) (W : Flag n a) : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {Y | ∀ i, ∀ y ∈ W i, Y *ᵥ y ∈ W i ∧ jAdj ε Y *ᵥ y ∈ W i}
  mul_mem' {X Y} hX hY i y hy := by
    refine ⟨?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec]; exact (hX i _ (hY i y hy).1).1
    · rw [jAdj_mul, ← Matrix.mulVec_mulVec]; exact (hY i _ (hX i y hy).2).2
  add_mem' {X Y} hX hY i y hy := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.add_mulVec]; exact (W i).add_mem (hX i y hy).1 (hY i y hy).1
    · rw [map_add, Matrix.add_mulVec]; exact (W i).add_mem (hX i y hy).2 (hY i y hy).2
  algebraMap_mem' c i y hy := by
    have e : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c = c • (1 : Matrix (Fin n) (Fin n) ℂ) := Algebra.algebraMap_eq_smul_one c
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.smul_mulVec, Matrix.one_mulVec]; exact (W i).smul_mem c hy
    · have e2 : jAdj ε (c • (1 : Matrix (Fin n) (Fin n) ℂ)) = (star c) • 1 := by
        simp only [jAdj_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Jm_mul_self]
      rw [e, e2, Matrix.smul_mulVec, Matrix.one_mulVec]; exact (W i).smul_mem _ hy
theorem jAdj_mem_qAlg {ε : Fin n → Bool} {W : Flag n a} {Y : Matrix (Fin n) (Fin n) ℂ} (h : Y ∈ qAlg ε W) :
    jAdj ε Y ∈ qAlg ε W := fun i y hy => ⟨(h i y hy).2, by rw [jAdj_jAdj]; exact (h i y hy).1⟩
instance (ε : Fin n → Bool) (W : Flag n a) : FiniteDimensional ℂ (qAlg ε W) :=
  inferInstanceAs (FiniteDimensional ℂ (Subalgebra.toSubmodule (qAlg ε W)))
instance (ε : Fin n → Bool) (W : Flag n a) : FiniteDimensional ℝ (qAlg ε W) :=
  Module.Finite.trans ℂ _
abbrev QA (ε : Fin n → Bool) (W : Flag n a) : Type := RegNorm (qAlg ε W)
def qMat {ε : Fin n → Bool} {W : Flag n a} (x : QA ε W) : Matrix (Fin n) (Fin n) ℂ :=
  ((RegNorm.toRegNorm (qAlg ε W)).symm x : qAlg ε W).1
def qAdj (ε : Fin n → Bool) (W : Flag n a) : QA ε W →ₗ[ℝ] QA ε W where
  toFun x := RegNorm.toRegNorm (qAlg ε W) ⟨jAdj ε (qMat x), jAdj_mem_qAlg ((RegNorm.toRegNorm (qAlg ε W)).symm x).2⟩
  map_add' x y := by
    apply (RegNorm.toRegNorm (qAlg ε W)).symm.injective
    apply Subtype.ext
    exact map_add (jAdj ε) (qMat x) (qMat y)
  map_smul' r x := by
    apply (RegNorm.toRegNorm (qAlg ε W)).symm.injective
    apply Subtype.ext
    exact map_smul (jAdj ε) r (qMat x)
theorem qMat_qAdj (ε : Fin n → Bool) (W : Flag n a) (x : QA ε W) : qMat (qAdj ε W x) = jAdj ε (qMat x) := rfl
theorem qMat_injective {ε : Fin n → Bool} {W : Flag n a} : Function.Injective (qMat (ε := ε) (W := W)) :=
  fun _ _ h => (RegNorm.toRegNorm (qAlg ε W)).symm.injective (Subtype.ext h)
theorem qMat_one {ε : Fin n → Bool} {W : Flag n a} : qMat (1 : QA ε W) = 1 := rfl
theorem qMat_mul {ε : Fin n → Bool} {W : Flag n a} (x y : QA ε W) : qMat (x * y) = qMat x * qMat y := rfl
theorem qAdj_one (ε : Fin n → Bool) (W : Flag n a) : qAdj ε W 1 = 1 :=
  qMat_injective (by rw [qMat_qAdj, qMat_one, jAdj_one])
theorem qAdj_mul (ε : Fin n → Bool) (W : Flag n a) (x y : QA ε W) : qAdj ε W (x * y) = qAdj ε W y * qAdj ε W x :=
  qMat_injective (by rw [qMat_qAdj, qMat_mul, jAdj_mul, qMat_mul, qMat_qAdj, qMat_qAdj])
abbrev qGroup (ε : Fin n → Bool) (W : Flag n a) : Subgroup (QA ε W)ˣ :=
  formGroup (qAdj ε W) (qAdj_one ε W) (qAdj_mul ε W) 1
end GlobalTheory.CompanionTheory.ModP


