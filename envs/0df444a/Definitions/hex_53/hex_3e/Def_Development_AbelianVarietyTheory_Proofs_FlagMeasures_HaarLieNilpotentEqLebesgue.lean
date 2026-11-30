-- Prove2me | Definitions.hex_53.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgue
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgue
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T03:44:29.241225+00:00
-- url     : https://prove2.me/theorems/533e3bb5-a637-5951-97c0-5661cb92d897
-- title:
--   Haar Lie Nilpotent Eq Lebesgue
-- statement:
--   Definitions and structural lemmas for Haar Lie Nilpotent Eq Lebesgue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarLieNilpotentEqLebesgue.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_66.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselUnitaryHaarUniqueStatement
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
import Definitions.hex_9d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PowApplyEqZeroOfStrictUpper
import Theorems.hex_25.hex_8d.Thm_Formalism_FourierDecayAlt_P_B5_exp_mem
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_89.hex_47.Thm_GlobalTheory_Amp_NCoord_Bof_pEl
import Theorems.hex_92.hex_81.Thm_GlobalTheory_Amp_NCoord_H_e
import Theorems.hex_c1.hex_1b.Thm_GlobalTheory_Amp_NCoord_H_es
import Theorems.hex_b3.hex_14.Thm_GlobalTheory_Amp_NCoord_H_w
import Theorems.hex_06.hex_0a.Thm_GlobalTheory_Amp_NCoord_Sof_pEl
import Theorems.hex_ef.hex_bf.Thm_GlobalTheory_Amp_NCoord_cOf_coord
import Theorems.hex_f9.hex_5f.Thm_GlobalTheory_Amp_NCoord_coord_homeo
import Theorems.hex_be.hex_ca.Thm_GlobalTheory_Amp_NCoord_det_upper
import Theorems.hex_3b.hex_72.Thm_GlobalTheory_Amp_NCoord_idx_cases
import Theorems.hex_2c.hex_76.Thm_GlobalTheory_Amp_NCoord_sum_three
import Theorems.hex_bb.hex_08.Thm_GlobalTheory_Amp_NHaar_upper_zero
import Theorems.hex_0e.hex_1d.Thm_GlobalTheory_Amp_Rad_H_es
import Theorems.hex_09.hex_08.Thm_GlobalTheory_Amp_UEmb_det_upper
import Theorems.hex_82.hex_9a.Thm_GlobalTheory_Amp_UEmb_idx_cases
import Theorems.hex_a5.hex_8f.Thm_GlobalTheory_Amp_UEmb_sum_idx
import Theorems.hex_73.hex_1e.Thm_GlobalTheory_Amp_UEmb_uEmb_one
import Theorems.hex_4e.hex_e1.Thm_GlobalTheory_Amp_UEmb_u_ee
import Theorems.hex_4f.hex_b3.Thm_GlobalTheory_Amp_UEmb_u_em
import Theorems.hex_4d.hex_d2.Thm_GlobalTheory_Amp_UEmb_u_es
import Theorems.hex_cb.hex_16.Thm_GlobalTheory_Amp_UEmb_u_me
import Theorems.hex_5f.hex_0c.Thm_GlobalTheory_Amp_UEmb_u_mm
import Theorems.hex_3d.hex_d5.Thm_GlobalTheory_Amp_UEmb_u_ms
import Theorems.hex_12.hex_00.Thm_GlobalTheory_StrictUpperNilpotentFlagMeasures_pow_apply_eq_zero_of_strictUpper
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.NCoord
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.NLie
variable {k r : ℕ}
def TN (k r : ℕ) : Submodule ℝ (Mat k r) where
  carrier := {X | Xᴴ * Hpk k r + Hpk k r * X = 0 ∧
    (∀ (a : Fin r) (i : Fin (2 * r + k + 1)), a.val ≤ i.val → X i (eI k r a) = 0) ∧
    ∀ i j : Fin (2 * r + k + 1), r ≤ j.val → j.val ≤ r + k → r ≤ i.val → X i j = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    refine ⟨?_, fun a i h => by simp [h2 a i h, g2 a i h], fun i j a b c => by simp [h3 i j a b c, g3 i j a b c]⟩
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, h1, g1, add_zero]
  smul_mem' := by
    rintro c X ⟨h1, h2, h3⟩
    refine ⟨?_, fun a i h => by simp [h2 a i h], fun i j a b c => by simp [h3 i j a b c]⟩
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, star_trivial, ← smul_add, h1, smul_zero]
theorem tangent_mem {γ : ℝ → Mat k r} {X : Mat k r} (h : ∀ t, γ t ∈ Nset k r) (h0 : γ 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => γ t i j) (X i j) 0) : X ∈ TN k r := by
  have hc : ∀ i j c, (∀ t, γ t i j = c) → X i j = 0 := fun i j c hc =>
    (hd i j).unique (by simp only [hc]; exact hasDerivAt_const _ _)
  refine ⟨?_, fun a i hi => hc _ _ _ fun t => (h t).2.1 a i hi, fun i j a b c => hc _ _ _ fun t => (h t).2.2 i j a b c⟩
  ext i j
  have h1 : HasDerivAt (fun t => ∑ l, (∑ m, star (γ t m i) * Hpk k r m l) * γ t l j)
      (∑ l, ((∑ m, star (X m i) * Hpk k r m l) * γ 0 l j + (∑ m, star (γ 0 m i) * Hpk k r m l) * X l j)) 0 :=
    HasDerivAt.fun_sum fun l _ => (HasDerivAt.fun_sum fun m _ => ((hd m i).star).mul_const _).fun_mul (hd l j)
  have h2 : (fun t => ∑ l, (∑ m, star (γ t m i) * Hpk k r m l) * γ t l j) = fun _ => Hpk k r i j := by
    funext t
    have : (γ t)ᴴ * Hpk k r * γ t = Hpk k r := (h t).1
    simpa [Matrix.mul_apply] using congrFun (congrFun this i) j
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const _ _)
  rw [h0] at h3
  simpa [Matrix.mul_apply, Matrix.one_apply, Finset.sum_add_distrib, apply_ite star] using h3
theorem TN_rel {X : Mat k r} (hX : X ∈ TN k r) (i j : Fin (2 * r + k + 1)) :
    (Hpk k r *ᵥ fun l => X l j) i = -star ((Hpk k r *ᵥ fun l => X l i) j) := by
  have h := congrFun (congrFun hX.1 i) j
  have hH : (Hpk k r)ᴴ = Hpk k r := (hpkFacts k r).1
  have : Xᴴ * Hpk k r = (Hpk k r * X)ᴴ := by rw [conjTranspose_mul, hH]
  rw [this] at h
  simp only [Matrix.add_apply, conjTranspose_apply, Matrix.mul_apply, Matrix.zero_apply] at h
  simp only [Matrix.mulVec, dotProduct]
  linear_combination h
theorem TN_ss {X : Mat k r} (hX : X ∈ TN k r) (a b : Fin r) :
    X (esI k r a) (esI k r b) = -star (X (eI k r b) (eI k r a)) := by
  simpa only [H_e, H_es] using TN_rel hX (eI k r a) (esI k r b)
theorem TN_es {X : Mat k r} (hX : X ∈ TN k r) (a b : Fin r) :
    X (eI k r a) (esI k r b) = -star (X (eI k r b) (esI k r a)) := by
  simpa only [H_e, H_es] using TN_rel hX (esI k r a) (esI k r b)
theorem TN_ew {X : Mat k r} (hX : X ∈ TN k r) (a : Fin r) (j : Fin (k + 1)) :
    ‖X (eI k r a) (wI k r j)‖ = ‖X (wI k r j) (esI k r a)‖ := by
  have h := TN_rel hX (esI k r a) (wI k r j)
  rw [H_es, H_w, Hb, Matrix.mulVec_diagonal] at h
  rw [h]
  split_ifs <;> simp
theorem TN_upper {X : Mat k r} (hX : X ∈ TN k r) (i j : Fin (2 * r + k + 1)) (h : j.val ≤ i.val) : X i j = 0 := by
  rcases idx_cases j with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact hX.2.1 b i h
  · have := b.isLt
    have h1 : (wI k r b).val = r + b.val := rfl
    exact hX.2.2 _ _ (by omega) (by omega) (by omega)
  · have := b.isLt
    have h1 : (esI k r b).val = 2 * r + k - b.val := rfl
    have := i.isLt
    obtain ⟨a, rfl⟩ : ∃ a, i = esI k r a := ⟨⟨2 * r + k - i.val, by omega⟩, Fin.ext (by simp [esI]; omega)⟩
    have h2 : (esI k r a).val = 2 * r + k - a.val := rfl
    have := a.isLt
    rw [TN_ss hX, hX.2.1 a (eI k r b) (by show a.val ≤ b.val; omega)]
    simp
theorem pow_upper {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} (hX : ∀ i j : Fin m, j.val ≤ i.val → X i j = 0) (n : ℕ) :
    ∀ i j : Fin m, j.val < i.val + n → (X ^ n) i j = 0 := by
  first
  | exact @_root_.GlobalTheory.StrictUpperNilpotentFlagMeasures.pow_apply_eq_zero_of_strictUpper
  | exact _root_.GlobalTheory.StrictUpperNilpotentFlagMeasures.pow_apply_eq_zero_of_strictUpper
  | (apply _root_.GlobalTheory.StrictUpperNilpotentFlagMeasures.pow_apply_eq_zero_of_strictUpper <;> assumption)
  | (intros; apply _root_.GlobalTheory.StrictUpperNilpotentFlagMeasures.pow_apply_eq_zero_of_strictUpper <;> assumption)
  | (intros; apply @_root_.GlobalTheory.StrictUpperNilpotentFlagMeasures.pow_apply_eq_zero_of_strictUpper <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.StrictUpperNilpotentFlagMeasures.pow_apply_eq_zero_of_strictUpper ..)
theorem exp_upper {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} (hX : ∀ i j : Fin m, j.val ≤ i.val → X i j = 0) :
    NormedSpace.exp X = ∑ n ∈ Finset.range (m + 2), ((n.factorial : ℂ)⁻¹) • X ^ n := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine tsum_eq_sum fun n hn => ?_
  have : X ^ n = 0 := by
    ext i j
    rw [Finset.mem_range] at hn
    exact pow_upper hX n i j (by omega)
  rw [this, smul_zero]
theorem exp_mem {X : Mat k r} (hX : X ∈ TN k r) : NormedSpace.exp X ∈ Nset k r := by
  have hH : Hpk k r * Hpk k r = 1 := (hpkFacts k r).2.1
  have key : ∀ i j : Fin (2 * r + k + 1), (∀ l : Fin (2 * r + k + 1), i.val ≤ l.val → X l j = 0) →
      NormedSpace.exp X i j = if i = j then 1 else 0 := by
    intro i j h
    rw [exp_upper (TN_upper hX), Finset.sum_range_succ', Matrix.add_apply, Matrix.sum_apply, Finset.sum_eq_zero]
    · simp [Matrix.one_apply]
    · intro n _
      rw [Matrix.smul_apply, pow_succ, Matrix.mul_apply, Finset.sum_eq_zero, smul_zero]
      intro l _
      by_cases hl : l.val < i.val
      · rw [pow_upper (TN_upper hX) n i l (by omega), zero_mul]
      · rw [h l (by omega), mul_zero]
  refine ⟨?_, fun a i hi => key _ _ fun l hl => hX.2.1 a l (by omega),
    fun i j a b c => key _ _ fun l hl => hX.2.2 l j a b (by omega)⟩
  show (NormedSpace.exp X)ᴴ * Hpk k r * NormedSpace.exp X = Hpk k r
  have hi : (Hpk k r)⁻¹ = Hpk k r := Matrix.inv_eq_left_inv hH
  have h1 : Xᴴ = Hpk k r * (-X) * (Hpk k r)⁻¹ := by
    have h2 : Xᴴ * Hpk k r = Hpk k r * (-X) := by rw [Matrix.mul_neg]; exact eq_neg_of_add_eq_zero_left hX.1
    rw [hi, ← h2, Matrix.mul_assoc, hH, Matrix.mul_one]
  rw [← Matrix.exp_conjTranspose, h1, Matrix.exp_conj _ _ ((Matrix.isUnit_iff_isUnit_det _).2
    (Matrix.isUnit_det_of_left_inverse hH)), hi, Matrix.mul_assoc _ (Hpk k r) (Hpk k r), hH, Matrix.mul_one, Matrix.mul_assoc,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left, neg_add_cancel, NormedSpace.exp_zero, Matrix.mul_one]
open scoped Matrix.Norms.Operator in
theorem deriv_exp {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) i j) (X i j) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  let e : Matrix (Fin m) (Fin m) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
theorem lieOf_eq : lieOf (Nset k r) = TN k r := by
  ext X
  constructor
  · intro h
    exact tangent_mem (γ := fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) h (by simp) (deriv_exp X)
  · intro h t
    exact exp_mem ((TN k r).smul_mem t h)
def rl (m : ℕ) : Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin m × Bool) where
  toFun X := WithLp.toLp 2 (realifyFun X)
  map_add' X Y := by ext p; simp only [realifyFun, PiLp.add_apply]; split_ifs <;> simp
  map_smul' c X := by ext p; simp only [realifyFun, PiLp.smul_apply]; split_ifs <;> simp
theorem unrealify_rl {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : unrealify (rl m X) = X := by
  ext i j; apply Complex.ext <;> simp [unrealify, rl, realifyFun]
theorem norm_rl {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : ‖rl m X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, rl, realifyFun, LinearMap.coe_mk, AddHom.coe_mk,
    Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp; ring
theorem lieE_eq : lieE (Nset k r) = (TN k r).map (rl _) := by
  rw [lieE, lieOf_eq, ← Submodule.span_eq ((TN k r).map (rl _))]
  rfl
theorem mem_lieE {x : EuclideanSpace ℝ _} (hx : x ∈ lieE (Nset k r)) : unrealify x ∈ TN k r := by
  rw [lieE_eq] at hx
  obtain ⟨X, hX, rfl⟩ := hx
  rwa [unrealify_rl]
theorem rl_unrealify {m : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin m × Bool)) : rl m (unrealify x) = x := by
  ext ⟨i, j, b⟩; cases b <;> simp [unrealify, rl, realifyFun]
theorem sum_three' (f : Fin (2 * r + k + 1) → ℝ) :
    ∑ i, f i = ∑ a, f (eI k r a) + ∑ j, f (wI k r j) + ∑ a, f (esI k r a) := by
  exact_mod_cast sum_three fun i => (f i : ℂ)
theorem sum_UT (f : Fin r → Fin r → ℝ) :
    ∑ a, ∑ b, f a b = ∑ p : UT r, f p.1.1 p.1.2 + ∑ p : UT r, f p.1.2 p.1.1 + ∑ a, f a a := by
  have h : ∀ g : Fin r → Fin r → ℝ, ∑ p : UT r, g p.1.1 p.1.2 = ∑ a, ∑ b, if a < b then g a b else 0 := by
    intro g
    rw [← Fintype.sum_prod_type' (fun a b => if a < b then g a b else 0), ← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun p : Fin r × Fin r => p.1 < p.2) _ (by simp) fun p => g p.1 p.2).symm
  rw [h f, h fun a b => f b a, Finset.sum_comm (f := fun a b => if a < b then f b a else 0),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show f a a = ∑ b, if a = b then f a b else 0 by simp, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.not_gt, h.ne']
theorem norm_TN {X : Mat k r} (hX : X ∈ TN k r) : ‖rl _ X‖ ^ 2 =
    2 * ∑ p : UT r, ‖X (eI k r p.1.1) (eI k r p.1.2)‖ ^ 2 + (2 * ∑ b, ∑ j, ‖X (wI k r j) (esI k r b)‖ ^ 2 +
      (2 * ∑ p : UT r, ‖X (eI k r p.1.1) (esI k r p.1.2)‖ ^ 2 + ∑ a, (X (eI k r a) (esI k r a)).im ^ 2)) := by
  have hwe : ∀ j a, X (wI k r j) (eI k r a) = 0 := fun j a => hX.2.1 a _ (by simp [wI]; omega)
  have hse : ∀ b a, X (esI k r b) (eI k r a) = 0 := fun j a => hX.2.1 a _ (by simp [esI]; omega)
  have hww : ∀ j l, X (wI k r j) (wI k r l) = 0 := fun j l =>
    hX.2.2 _ _ (by simp [wI]) (by simp [wI]; omega) (by simp [wI])
  have hsw : ∀ b l, X (esI k r b) (wI k r l) = 0 := fun j l =>
    hX.2.2 _ _ (by simp [wI]) (by simp [wI]; omega) (by simp [esI]; omega)
  have hee : ∑ a, ∑ b, ‖X (eI k r a) (eI k r b)‖ ^ 2 = ∑ p : UT r, ‖X (eI k r p.1.1) (eI k r p.1.2)‖ ^ 2 := by
    rw [sum_UT, Finset.sum_eq_zero (s := Finset.univ) (f := fun a => ‖X (eI k r a) (eI k r a)‖ ^ 2)
      fun a _ => by simp [hX.2.1 a (eI k r a) le_rfl],
      Finset.sum_eq_zero (s := Finset.univ) (f := fun p : UT r => ‖X (eI k r p.1.2) (eI k r p.1.1)‖ ^ 2)
      fun p _ => by simp [hX.2.1 p.1.1 (eI k r p.1.2) p.2.le], add_zero, add_zero]
  have hes : ∑ a, ∑ b, ‖X (eI k r a) (esI k r b)‖ ^ 2 =
      2 * ∑ p : UT r, ‖X (eI k r p.1.1) (esI k r p.1.2)‖ ^ 2 + ∑ a, (X (eI k r a) (esI k r a)).im ^ 2 := by
    rw [sum_UT, two_mul]
    congr 2
    · exact Finset.sum_congr rfl fun p _ => by rw [TN_es hX]; simp
    · funext a
      have := congrArg Complex.re (TN_es hX a a)
      simp at this
      rw [Complex.sq_norm, Complex.normSq_apply, show (X (eI k r a) (esI k r a)).re = 0 by linarith]
      ring
  rw [norm_rl]
  simp only [sum_three' (k := k) (r := r), Finset.sum_add_distrib, hwe, hse, hww, hsw, TN_ew hX, TN_ss hX,
    norm_neg, norm_star]
  rw [hes, Finset.sum_comm (f := fun a b => ‖X (eI k r b) (eI k r a)‖ ^ 2), hee,
    Finset.sum_comm (f := fun j b => ‖X (wI k r j) (esI k r b)‖ ^ 2)]
  simp; ring
abbrev EE (k r : ℕ) := (UT r → ℂ) × PPar k r
def Phi (q : EE k r) : Mat k r := uEmb k r (upper q.1) * pOf k r q.2
theorem Phi_mem (q : EE k r) : Phi q ∈ Nset k r := (coord_homeo k r).1.mapsTo trivial
theorem upper_zero : upper (0 : UT r → ℂ) = 1 := by
  ext a b
  by_cases h : a < b <;> simp [upper, h, Matrix.one_apply]
  exact h.ne
theorem Phi_zero : Phi (0 : EE k r) = 1 := by
  rw [Phi, Prod.fst_zero, upper_zero, GlobalTheory.Amp.UEmb.uEmb_one, Matrix.one_mul]
  ext i j
  simp [pOf, pEl, skewM, herm, Matrix.one_apply]
theorem smooth_upper (a b : Fin r) : ContDiff ℝ 1 fun x : UT r → ℂ => upper x a b := by
  unfold upper
  split_ifs <;> fun_prop
theorem smooth_upper_inv (a b : Fin r) : ContDiff ℝ 1 fun x : UT r → ℂ => (upper x)⁻¹ a b := by
  have : (fun x : UT r → ℂ => (upper x)⁻¹ a b) = fun x => (upper x).adjugate a b := by
    funext x; rw [Matrix.inv_def, det_upper]; simp
  rw [this]
  simp only [Matrix.adjugate_apply, Matrix.det_apply', Matrix.updateRow_apply]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  split_ifs
  · exact contDiff_const
  · exact smooth_upper _ _
theorem smooth_star {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 fun x => star (f x) := Complex.conjCLE.contDiff.comp hf
theorem smooth_Phi (i j : Fin (2 * r + k + 1)) : ContDiff ℝ 1 fun q : EE k r => Phi q i j := by
  simp only [Phi, Matrix.mul_apply]
  refine ContDiff.sum fun l _ => ContDiff.mul ?_ ?_
  · refine ContDiff.comp (g := fun x => uEmb k r (upper x) i l) ?_ contDiff_fst
    unfold uEmb
    split_ifs
    · exact smooth_upper _ _
    · exact smooth_star (smooth_upper_inv _ _)
    all_goals exact contDiff_const
  · refine ContDiff.comp (g := fun x => pOf k r x l j) ?_ contDiff_snd
    have hB : ∀ a b, ContDiff ℝ 1 fun x : PPar k r => x.1 a b := fun a b => by fun_prop
    have hS : ∀ a b, ContDiff ℝ 1 fun x : PPar k r => skewM x.2.1 x.2.2 a b := fun a b => by
      unfold skewM
      split_ifs
      · fun_prop
      · exact (smooth_star (by fun_prop)).neg
      · exact (Complex.ofRealCLM.contDiff.comp (by fun_prop)).mul contDiff_const
    unfold pOf pEl herm Matrix.mulVec dotProduct
    simp only [Pi.star_apply]
    split_ifs
    · exact contDiff_const
    · exact (ContDiff.sum fun _ _ => (smooth_star (hB _ _)).mul contDiff_const).neg
    · exact hB _ _
    · exact (hS _ _).sub ((ContDiff.sum fun _ _ => (smooth_star (hB _ _)).mul
        (ContDiff.sum fun _ _ => contDiff_const.mul (hB _ _))).div_const _)
    · exact contDiff_const
def Dm (k r : ℕ) : EE k r →ₗ[ℝ] Mat k r where
  toFun v := Matrix.of fun i j => fderiv ℝ (fun q : EE k r => Phi q i j) 0 v
  map_add' v w := by ext i j; simp
  map_smul' c v := by ext i j; simp
theorem deriv_Phi (v : EE k r) (i j : Fin (2 * r + k + 1)) :
    HasDerivAt (fun t : ℝ => Phi (t • v) i j) (Dm k r v i j) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h2 := ((smooth_Phi (k := k) (r := r) i j).differentiable (by simp) 0).hasFDerivAt
  exact h2.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
theorem Dm_mem (v : EE k r) : Dm k r v ∈ TN k r :=
  tangent_mem (γ := fun t : ℝ => Phi (t • v)) (fun _ => Phi_mem _) (by simp [Phi_zero]) (deriv_Phi v)
theorem deriv_lin (c : ℂ) : HasDerivAt (fun t : ℝ => t • c) c 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
theorem Dm_ee (v : EE k r) (p : UT r) : Dm k r v (eI k r p.1.1) (eI k r p.1.2) = v.1 p := by
  refine (deriv_Phi v _ _).unique ?_
  have : ∀ q : EE k r, Phi q (eI k r p.1.1) (eI k r p.1.2) = q.1 p := fun q =>
    congrFun (congrArg Prod.fst (cOf_coord q)) p
  simp only [this]
  exact deriv_lin _
theorem Dm_ws (v : EE k r) (j : Fin (k + 1)) (b : Fin r) : Dm k r v (wI k r j) (esI k r b) = v.2.1 b j := by
  refine (deriv_Phi v _ _).unique ?_
  have : ∀ q : EE k r, Phi q (wI k r j) (esI k r b) = q.2.1 b j := fun q => by
    rw [Phi, Matrix.mul_apply, GlobalTheory.Amp.UEmb.sum_idx]
    have h := congrFun (congrFun (Bof_pEl q.2.1 (skewM q.2.2.1 q.2.2.2)) b) j
    change ∑ a, uEmb k r _ (GlobalTheory.Amp.UEmb.mI k r j) _ * _ + (∑ a, uEmb k r _ (GlobalTheory.Amp.UEmb.mI k r j) _ * _ +
      ∑ a, uEmb k r _ (GlobalTheory.Amp.UEmb.mI k r j) _ * _) = _
    simp [GlobalTheory.Amp.UEmb.u_me, GlobalTheory.Amp.UEmb.u_mm, GlobalTheory.Amp.UEmb.u_ms]
    exact h
  simp only [this]
  exact deriv_lin _
theorem Dm_es (v : EE k r) (a b : Fin r) : Dm k r v (eI k r a) (esI k r b) = skewM v.2.2.1 v.2.2.2 a b := by
  refine (deriv_Phi v _ _).unique ?_
  have h1 : ∀ q : EE k r, Phi q (eI k r a) (esI k r b) =
      ∑ c, upper q.1 a c * (skewM q.2.2.1 q.2.2.2 c b - herm (Hb k) (q.2.1 b) (q.2.1 c) / 2) := fun q => by
    rw [Phi, Matrix.mul_apply, GlobalTheory.Amp.UEmb.sum_idx]
    simp only [GlobalTheory.Amp.UEmb.u_ee, GlobalTheory.Amp.UEmb.u_em, GlobalTheory.Amp.UEmb.u_es, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := congrFun (congrFun (Sof_pEl q.2.1 (skewM q.2.2.1 q.2.2.2)) c) b
    rw [Sof, Bof_pEl] at h
    rw [← h, pOf]; ring
  have h2 : ∀ t : ℝ, Phi (t • v) (eI k r a) (esI k r b) =
      ∑ c, ((1 : Matrix (Fin r) (Fin r) ℂ) a c + t • (upper v.1 a c - (1 : Matrix (Fin r) (Fin r) ℂ) a c)) *
        (t • skewM v.2.2.1 v.2.2.2 c b - (t • (1 : ℂ)) * (t • (herm (Hb k) (v.2.1 b) (v.2.1 c) / 2))) := fun t => by
    rw [h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    · by_cases h : a < c
      · simp [upper, h, Matrix.one_apply, h.ne]
      · simp [upper, h, Matrix.one_apply]
    · congr 1
      · unfold skewM
        split_ifs <;> simp [mul_assoc]
      · simp [herm, Matrix.mulVec_smul, mul_div_assoc]
  simp only [h2]
  have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun (c : Fin r) _ =>
    ((deriv_lin (upper v.1 a c - (1 : Matrix (Fin r) (Fin r) ℂ) a c)).const_add
      ((1 : Matrix (Fin r) (Fin r) ℂ) a c)).fun_mul ((deriv_lin (skewM v.2.2.1 v.2.2.2 c b)).fun_sub
        ((deriv_lin 1).fun_mul (deriv_lin (herm (Hb k) (v.2.1 b) (v.2.1 c) / 2))))
  convert h3 using 1
  simp [Matrix.one_apply]
theorem Dm_surj {X : Mat k r} (hX : X ∈ TN k r) : ∃ v, Dm k r v = X := by
  let v : EE k r := (fun p => X (eI k r p.1.1) (eI k r p.1.2), fun b j => X (wI k r j) (esI k r b),
    fun p => X (eI k r p.1.1) (esI k r p.1.2), fun a => (X (eI k r a) (esI k r a)).im)
  refine ⟨v, ?_⟩
  have h := norm_TN ((TN k r).sub_mem (Dm_mem v) hX)
  simp only [Matrix.sub_apply, Dm_ee, Dm_ws, Dm_es] at h
  have h1 : ∀ p : UT r, skewM v.2.2.1 v.2.2.2 p.1.1 p.1.2 = X (eI k r p.1.1) (esI k r p.1.2) := fun p => by
    simp [skewM, p.2, v]
  have h2 : ∀ a, (skewM v.2.2.1 v.2.2.2 a a).im = (X (eI k r a) (esI k r a)).im := fun p => by
    simp [skewM, v]
  simp only [h1, h2, Complex.sub_im, v, sub_self] at h
  have h3 : rl _ (Dm k r v - X) = 0 := by simpa using h
  rw [← sub_eq_zero, ← unrealify_rl (Dm k r v - X), h3, ← map_zero (rl _), unrealify_rl]
theorem Dm_inj : Function.Injective fun v : EE k r => rl _ (Dm k r v) := by
  refine (injective_iff_map_eq_zero ((rl _).comp (Dm k r))).2 fun v hv => ?_
  have hv' : Dm k r v = 0 := by
    rw [← unrealify_rl (Dm k r v), show rl _ (Dm k r v) = 0 from hv, ← map_zero (rl _), unrealify_rl]
  obtain ⟨x, B, s, t⟩ := v
  simp only [Prod.mk_eq_zero]
  refine ⟨funext fun p => ?_, funext fun b => funext fun j => ?_, funext fun p => ?_, funext fun a => ?_⟩
  · simpa [hv'] using (Dm_ee (x, B, s, t) p).symm
  · simpa [hv'] using (Dm_ws (x, B, s, t) j b).symm
  · simpa [hv', skewM, p.2] using (Dm_es (x, B, s, t) p.1.1 p.1.2).symm
  · simpa [hv', skewM] using (Dm_es (x, B, s, t) a a).symm
def LL (k r : ℕ) : EE k r ≃L[ℝ] lieE (Nset k r) :=
  (LinearEquiv.ofBijective (((rl _).comp (Dm k r)).codRestrict (lieE (Nset k r))
    fun v => by rw [lieE_eq]; exact ⟨_, Dm_mem v, rfl⟩)
    ⟨fun v w h => Dm_inj (congrArg Subtype.val h), fun x => by
      obtain ⟨v, hv⟩ := Dm_surj (mem_lieE x.2)
      exact ⟨v, Subtype.ext (by show rl _ (Dm k r v) = _; rw [hv, rl_unrealify])⟩⟩).toContinuousLinearEquiv
instance haarP : (volume : Measure ((UT r → ℂ) × (Fin r → ℝ))).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _
instance haarB : (volume : Measure (Fin r → Fin (k + 1) → ℂ)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure _
instance haarPPar : (volume : Measure (PPar k r)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
instance haarEE : (volume : Measure (EE k r)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
end GlobalTheory.Amp.NLie


