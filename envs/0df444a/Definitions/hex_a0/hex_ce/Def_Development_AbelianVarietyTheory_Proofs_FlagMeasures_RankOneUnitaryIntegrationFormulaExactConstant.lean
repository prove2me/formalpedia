-- Prove2me | Definitions.hex_a0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankOneUnitaryIntegrationFormulaExactConstant
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankOneUnitaryIntegrationFormulaExactConstant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:58:47.639714+00:00
-- url     : https://prove2.me/theorems/a0ced73c-b5aa-5052-88e6-a30486885c1c
-- title:
--   Rank One Unitary Integration Formula Exact Constant
-- statement:
--   Definitions and structural lemmas for Rank One Unitary Integration Formula Exact Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RankOneUnitaryIntegrationFormulaExactConstant.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_d9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFrameConjUnitaryBlockEqUnitaryComplement
import Definitions.hex_49.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarVolumeThinTubeUnitaryProductAsymptoticStatement
import Definitions.hex_5b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbabilityStatement
import Theorems.hex_82.hex_3b.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_eq
import Theorems.hex_4c.hex_43.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mid
import Theorems.hex_b0.hex_29.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mul
import Theorems.hex_d9.hex_98.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_one
import Theorems.hex_0f.hex_c6.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_out_col
import Theorems.hex_f2.hex_31.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_out_row
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ca.hex_eb.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_emb_mid
import Theorems.hex_46.hex_d7.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_emb_mul
import Theorems.hex_54.hex_91.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_emb_out_col
import Theorems.hex_29.hex_8c.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_emb_out_row
import Theorems.hex_0f.hex_73.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_emb_wI
import Theorems.hex_a8.hex_09.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_wI_mid
import Theorems.hex_67.hex_df.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mid
import Theorems.hex_30.hex_c2.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mul
import Theorems.hex_d5.hex_a2.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_one
import Theorems.hex_5c.hex_3d.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_out_col
import Theorems.hex_1b.hex_c8.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_out_row
import Theorems.hex_9d.hex_0f.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_wI
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f3.hex_63.Thm_Formalism_FourierDecayAlt_P_unipotent_weyl_properties
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3e.hex_34.Thm_GlobalTheory_TubeDeriv_Jet_congr
import Theorems.hex_42.hex_69.Thm_GlobalTheory_Tube_blk_cc
import Theorems.hex_84.hex_f8.Thm_GlobalTheory_Tube_blk_cl
import Theorems.hex_71.hex_68.Thm_GlobalTheory_Tube_blk_lc
import Theorems.hex_09.hex_aa.Thm_GlobalTheory_Tube_blk_ll
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_Tube_comp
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Tube.blk_cc
attribute [local simp] GlobalTheory.Tube.blk_cl
attribute [local simp] GlobalTheory.Tube.blk_lc
attribute [local simp] GlobalTheory.Tube.blk_ll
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.RankOneExact
open Formalism.FourierDecayAlt.B2 (embWb UWb zWeight)
open Formalism.FourierDecayAlt.P.RankOneEmbeddings.Wb
variable {k r : ℕ}
abbrev Mb (k : ℕ) := Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ
def pad (k r : ℕ) : Mb k →ₗ[ℂ] Mat k r where
  toFun a := Matrix.of fun i j => if h : mid k r i ∧ mid k r j then
    a ⟨i.val - r, by have := h.1; omega⟩ ⟨j.val - r, by have := h.2; omega⟩ else 0
  map_add' a b := by
    ext i j
    by_cases h : mid k r i ∧ mid k r j
    · simp only [Matrix.add_apply, Matrix.of_apply, dif_pos h]
    · simp only [Matrix.add_apply, Matrix.of_apply, dif_neg h, add_zero]
  map_smul' c a := by
    ext i j
    by_cases h : mid k r i ∧ mid k r j
    · simp only [Matrix.smul_apply, Matrix.of_apply, dif_pos h, RingHom.id_apply]
    · simp only [Matrix.smul_apply, Matrix.of_apply, dif_neg h, smul_zero]
theorem pad_apply (a : Mb k) (i j : Fin (2 * r + k + 1)) : pad k r a i j = if h : mid k r i ∧ mid k r j then
    a ⟨i.val - r, by have := h.1; omega⟩ ⟨j.val - r, by have := h.2; omega⟩ else 0 := rfl
theorem emb_eq (a : Mb k) : embWb k r a = pad k r a + embWb k r 0 := by
  ext i j
  rw [Matrix.add_apply, pad_apply]
  by_cases h : mid k r i ∧ mid k r j
  · rw [dif_pos h, emb_mid _ _ _ h.1 h.2, emb_mid _ _ _ h.1 h.2]; simp
  · rw [dif_neg h, zero_add]
    by_cases hi : mid k r i
    · have hj : ¬ mid k r j := fun hj => h ⟨hi, hj⟩
      rw [emb_out_col _ _ _ hj, emb_out_col _ _ _ hj]
    · rw [emb_out_row _ _ _ hi, emb_out_row _ _ _ hi]
theorem emb_one : embWb k r 1 = 1 := by
  ext i j
  by_cases hi : mid k r i
  · by_cases hj : mid k r j
    · rw [emb_mid _ _ _ hi hj, Matrix.one_apply, Matrix.one_apply]
      have h1 := hi.1; have h2 := hj.1
      congr 1
      apply propext
      rw [Fin.ext_iff, Fin.ext_iff]
      simp only
      omega
    · rw [emb_out_col _ _ _ hj, Matrix.one_apply]
  · rw [emb_out_row _ _ _ hi, Matrix.one_apply]
theorem emb_inj : Function.Injective (embWb k r) := by
  intro a b h
  ext i j
  rw [← emb_wI (r := r) a, h, emb_wI]
theorem q_mul_q : embWb k r 0 * embWb k r 0 = embWb k r 0 := by rw [← emb_mul, mul_zero]
theorem emb_mul_q (a : Mb k) : embWb k r a * embWb k r 0 = embWb k r 0 := by rw [← emb_mul, mul_zero]
theorem q_mul_emb (a : Mb k) : embWb k r 0 * embWb k r a = embWb k r 0 := by rw [← emb_mul, zero_mul]
theorem pad_mul_q (a : Mb k) : pad k r a * embWb k r 0 = 0 := by
  have h := emb_mul_q (r := r) a
  rw [emb_eq a, add_mul, q_mul_q] at h
  simpa using h
theorem q_mul_pad (a : Mb k) : embWb k r 0 * pad k r a = 0 := by
  have h := q_mul_emb (r := r) a
  rw [emb_eq a, mul_add, q_mul_q] at h
  simpa using h
theorem pad_mul (a b : Mb k) : pad k r (a * b) = pad k r a * pad k r b := by
  have h := emb_mul (r := r) a b
  rw [emb_eq a, emb_eq b, emb_eq (a * b), mul_add, add_mul, add_mul, q_mul_q, pad_mul_q, q_mul_pad] at h
  simpa using h
def blk (k r : ℕ) : Mb k × ℂ →+* Mat k r where
  toFun p := pad k r p.1 + p.2 • embWb k r 0
  map_one' := by simp only [Prod.fst_one, Prod.snd_one, one_smul]; rw [← emb_eq, emb_one]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, pad_mul, q_mul_q,
      pad_mul_q, q_mul_pad, smul_zero, add_zero, zero_add, smul_smul, mul_comm]
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
theorem pad_cont : Continuous (pad k r) := LinearMap.continuous_of_finiteDimensional _
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
theorem exp_pad (X : Mb k) : NormedSpace.exp (pad k r X) = embWb k r (NormedSpace.exp X) := by
  have hc : Continuous (blk k r) := by
    show Continuous fun p : Mb k × ℂ => pad k r p.1 + p.2 • embWb k r 0
    exact (pad_cont.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have h := NormedSpace.map_exp (blk k r) hc (X, 0)
  have h1 : blk k r (X, 0) = pad k r X := by
    show pad k r X + (0 : ℂ) • embWb k r 0 = _
    simp
  rw [h1] at h
  refine h.symm.trans ?_
  show pad k r (NormedSpace.exp (X, (0 : ℂ))).1 + (NormedSpace.exp (X, (0 : ℂ))).2 • embWb k r 0 = _
  have e1 : (NormedSpace.exp (X, (0 : ℂ))).1 = NormedSpace.exp X := Prod.fst_exp (X, (0 : ℂ))
  have e2 : (NormedSpace.exp (X, (0 : ℂ))).2 = NormedSpace.exp 0 := Prod.snd_exp (X, (0 : ℂ))
  rw [e1, e2, NormedSpace.exp_zero, one_smul, ← emb_eq]
theorem uwb_eq : UWb k r = embWb k r '' UH (Hb k) := (Formalism.FourierDecayAlt.P.unipotent_weyl_properties k r).1
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
theorem lieOf_uwb : lieOf (UWb k r) = pad k r '' lieOf (UH (Hb k)) := by
  ext Y
  constructor
  · intro hY
    have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at hd
    have hm : ∀ u : ℝ, ∃ m, embWb k r m = NormedSpace.exp (u • Y) := by
      intro u
      have h := hY u
      rw [uwb_eq, Complex.coe_smul] at h
      obtain ⟨m, -, hm⟩ := h
      exact ⟨m, hm⟩
    have h1 : Y * embWb k r 0 = 0 := by
      have h := hd.mul_const (embWb k r 0)
      refine h.unique ((hasDerivAt_const (0 : ℝ) (embWb k r 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun u => ?_))
      obtain ⟨m, hm⟩ := hm u
      exact (congrArg (· * embWb k r 0) hm).symm.trans (emb_mul_q m)
    have h2 : embWb k r 0 * Y = 0 := by
      have h := hd.const_mul (embWb k r 0)
      refine h.unique ((hasDerivAt_const (0 : ℝ) (embWb k r 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun u => ?_))
      obtain ⟨m, hm⟩ := hm u
      exact (congrArg (embWb k r 0 * ·) hm).symm.trans (q_mul_emb m)
    have h3 : pad k r (Matrix.of fun i j => Y (wI k r i) (wI k r j)) = Y := by
      ext i j
      rw [pad_apply]
      by_cases h : mid k r i ∧ mid k r j
      · rw [dif_pos h, Matrix.of_apply]
        have a1 := h.1.1; have a2 := h.2.1
        congr 1 <;> (apply Fin.ext; simp only [wI]; omega)
      · rw [dif_neg h]
        by_cases hi : mid k r i
        · have hj : ¬ mid k r j := fun hj => h ⟨hi, hj⟩
          have := congrFun (congrFun h1 i) j
          simpa [Matrix.mul_apply, emb_out_col _ _ _ hj, eq_comm] using this
        · have := congrFun (congrFun h2 i) j
          simpa [Matrix.mul_apply, emb_out_row _ _ _ hi, eq_comm] using this
    refine ⟨_, fun t => ?_, h3⟩
    have h := hY t
    rw [← h3, ← map_smul, exp_pad, uwb_eq] at h
    obtain ⟨m, hm, e⟩ := h
    rw [← emb_inj e]; exact hm
  · rintro ⟨X, hX, rfl⟩ t
    rw [← map_smul, exp_pad, uwb_eq]
    exact ⟨_, hX t, rfl⟩
abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin m × Fin m × Bool)
def rea {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : Eu m := (WithLp.equiv 2 _).symm (realifyFun X)
theorem unrealify_rea {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : unrealify (rea X) = X := by
  ext i j; rfl
theorem rea_unrealify {m : ℕ} (x : Eu m) : rea (unrealify x) = x := by
  ext ⟨i, j, b⟩
  cases b <;> rfl
def padL (k r : ℕ) : Eu (k + 1) →ₗ[ℝ] Eu (2 * r + k + 1) where
  toFun x := WithLp.toLp 2 fun p => if h : mid k r p.1 ∧ mid k r p.2.1 then
    x (⟨p.1.val - r, by have := h.1; omega⟩, ⟨p.2.1.val - r, by have := h.2; omega⟩, p.2.2) else 0
  map_add' a b := by
    ext p
    by_cases h : mid k r p.1 ∧ mid k r p.2.1
    · simp only [PiLp.add_apply, dif_pos h]
    · simp only [PiLp.add_apply, dif_neg h, add_zero]
  map_smul' c a := by
    ext p
    by_cases h : mid k r p.1 ∧ mid k r p.2.1
    · simp only [PiLp.smul_apply, dif_pos h, RingHom.id_apply]
    · simp only [PiLp.smul_apply, dif_neg h, smul_zero]
theorem padL_apply (x : Eu (k + 1)) (p) : padL k r x p = if h : mid k r p.1 ∧ mid k r p.2.1 then
    x (⟨p.1.val - r, by have := h.1; omega⟩, ⟨p.2.1.val - r, by have := h.2; omega⟩, p.2.2) else 0 := rfl
theorem unrealify_padL (x : Eu (k + 1)) : unrealify (padL k r x) = pad k r (unrealify x) := by
  ext i j
  rw [pad_apply]
  unfold unrealify
  rw [padL_apply, padL_apply]
  by_cases h : mid k r i ∧ mid k r j
  · simp only [dif_pos h]
  · simp only [dif_neg h]; rfl
theorem padL_rea (X : Mb k) : padL k r (rea X) = rea (pad k r X) := by
  rw [← rea_unrealify (padL k r (rea X)), unrealify_padL, unrealify_rea]
theorem norm_padL (x : Eu (k + 1)) : ‖padL k r x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  symm
  refine Fintype.sum_of_injective
    (fun q : Fin (k + 1) × Fin (k + 1) × Bool => (wI k r q.1, wI k r q.2.1, q.2.2)) ?_ _ _ ?_ ?_
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq, wI, Fin.mk.injEq, add_right_inj] at h
    exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) h.2.2)
  · intro p hp
    rw [padL_apply, dif_neg]
    · simp
    · intro h
      apply hp
      have a1 := h.1; have a2 := h.2
      refine ⟨(⟨p.1.val - r, by omega⟩, ⟨p.2.1.val - r, by omega⟩, p.2.2), ?_⟩
      refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) rfl) <;> simp only [wI] <;> omega
  · rintro ⟨a, b, c⟩
    rw [padL_apply, dif_pos ⟨wI_mid a, wI_mid b⟩]
    simp [wI]
def padI (k r : ℕ) : Eu (k + 1) →ₗᵢ[ℝ] Eu (2 * r + k + 1) := ⟨padL k r, norm_padL⟩
theorem lieE_uwb : lieE (UWb k r) = (lieE (UH (Hb k))).map (padL k r) := by
  unfold lieE
  rw [Submodule.map_span, lieOf_uwb, Set.image_image, Set.image_image]
  congr 2
  funext X
  exact (padL_rea X).symm
def lieIso (k r : ℕ) : lieE (UH (Hb k)) ≃ₗᵢ[ℝ] lieE (UWb k r) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := ((padL k r).comp (lieE (UH (Hb k))).subtype).codRestrict _ (fun x => by
        rw [lieE_uwb]; exact ⟨x, x.2, rfl⟩)
      norm_map' := fun x => norm_padL x.1 } (by
    rintro ⟨y, hy⟩
    rw [lieE_uwb] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩)
def embA (k r : ℕ) (x : PI.MtM (k + 1)) : Mt k r := Matrix.of.symm (embWb k r (Matrix.of x))
def shell (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (s : ℝ) : Set (Mt k r) :=
  {m | |Complex.normSq (herm (Hpk k r) (Matrix.of m *ᵥ z') z) - Tz k r z * Tz k r z'| ≤ s}
end GlobalTheory.RankOneExact


