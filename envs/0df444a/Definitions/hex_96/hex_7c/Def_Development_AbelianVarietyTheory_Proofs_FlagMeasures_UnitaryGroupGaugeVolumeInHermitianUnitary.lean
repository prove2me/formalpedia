-- Prove2me | Definitions.hex_96.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupGaugeVolumeInHermitianUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupGaugeVolumeInHermitianUnitary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:48:29.652386+00:00
-- url     : https://prove2.me/theorems/967cbd9b-a46f-5f7f-8021-d0cb8a5092b6
-- title:
--   Unitary Group Gauge Volume In Hermitian Unitary
-- statement:
--   Definitions and structural lemmas for Unitary Group Gauge Volume In Hermitian Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGroupGaugeVolumeInHermitianUnitary.lean

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_ab.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbability
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3c.hex_c3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_mul_apply
import Theorems.hex_00.hex_77.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_row
import Theorems.hex_d7.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_tau_tau
import Theorems.hex_3e.hex_34.Thm_GlobalTheory_TubeDeriv_Jet_congr
import Theorems.hex_42.hex_69.Thm_GlobalTheory_Tube_blk_cc
import Theorems.hex_84.hex_f8.Thm_GlobalTheory_Tube_blk_cl
import Theorems.hex_71.hex_68.Thm_GlobalTheory_Tube_blk_lc
import Theorems.hex_09.hex_aa.Thm_GlobalTheory_Tube_blk_ll
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_Tube_comp
import Theorems.hex_ad.hex_5e.Thm_P2M_Formalism_QuantumDeterminants_BruhatBigCell_hpk_mul_apply__884182e8d623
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
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
namespace GlobalTheory.GaugeVolFixer
open PI.RhsWLim PI.RhsWLim.W
variable {k r : ℕ}
def pW (k r : ℕ) (c : Fin k) : Fin (2 * r + k + 1) := ⟨r + c.val, by omega⟩
theorem pW_inj : Function.Injective (pW k r) := fun a b h => Fin.ext (by
  have := congrArg Fin.val h; simp [pW] at this; exact this)
def Ew (k r : ℕ) : Matrix (Fin (2 * r + k + 1)) (Fin k) ℂ := fun i c => if i = pW k r c then 1 else 0
theorem EwT_Ew : (Ew k r)ᵀ * Ew k r = 1 := by
  ext c d
  rw [Matrix.mul_apply, Finset.sum_eq_single (pW k r d)]
  · simp only [Matrix.transpose_apply, Ew, Matrix.one_apply]
    by_cases h : c = d
    · subst h; simp
    · rw [if_neg (fun h' => h (pW_inj h').symm), if_neg h]; simp
  · intro i _ hi; simp [Ew, hi]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem Ew_conjT : (Ew k r)ᴴ = (Ew k r)ᵀ := by
  ext i c; simp [Ew, Matrix.conjTranspose_apply]
def iota (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
  1 - Ew k r * (Ew k r)ᵀ + Ew k r * A * (Ew k r)ᵀ
theorem iota_conjT (A : Matrix (Fin k) (Fin k) ℂ) : (iota (r := r) A)ᴴ = iota (r := r) Aᴴ := by
  unfold iota
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Ew_conjT]
  have : ((Ew k r)ᵀ)ᴴ = Ew k r := by rw [← Ew_conjT, Matrix.conjTranspose_conjTranspose]
  rw [this]
  simp only [Matrix.mul_assoc]
theorem tau_pW (c : Fin k) : HU.tau k r (pW k r c) = pW k r c := by
  apply Fin.ext; simp [HU.tau, pW]
theorem sgn_pW (c : Fin k) : HU.sgn k r (pW k r c) = 1 := by
  unfold HU.sgn; rw [if_neg (show (pW k r c).val ≠ r + k by show r + c.val ≠ r + k; omega)]
theorem hpk_mul_apply' {X : Type*} (A : Matrix (Fin (2 * r + k + 1)) X ℂ) (i : Fin (2 * r + k + 1)) (j : X) :
    (Hpk k r * A) i j = HU.sgn k r i * A (HU.tau k r i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (HU.tau k r i)]
  · rw [HU.hpk_row, if_pos rfl]
  · intro m _ hm
    rw [HU.hpk_row, if_neg hm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
theorem hpk_Ew : Hpk k r * Ew k r = Ew k r := by
  ext i c
  rw [hpk_mul_apply']
  simp only [Ew]
  by_cases h : HU.tau k r i = pW k r c
  · have hi : i = pW k r c := by rw [← HU.tau_tau i, h, tau_pW]
    rw [if_pos h, if_pos hi, hi, sgn_pW, mul_one]
  · have hi : i ≠ pW k r c := fun hi => h (by rw [hi, tau_pW])
    rw [if_neg h, if_neg hi, mul_zero]
theorem EwT_hpk : (Ew k r)ᵀ * Hpk k r = (Ew k r)ᵀ := by
  ext c j
  rw [Matrix.mul_apply, Finset.sum_eq_single (pW k r c)]
  · rw [Matrix.transpose_apply, Matrix.transpose_apply, Ew, if_pos rfl, one_mul, HU.hpk_row, tau_pW, sgn_pW, Ew]
  · intro b _ hb; rw [Matrix.transpose_apply, Ew, if_neg hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem EwT_bvec (j : Fin (2 * r + k + 1)) (hj : ∀ c, j ≠ pW k r c) : (Ew k r)ᵀ *ᵥ bvec j = 0 := by
  funext c
  rw [Matrix.mulVec, dotProduct]
  simp [bvec, Pi.single_apply, Ew, Matrix.transpose_apply, hj c]
theorem iota_fix (A : Matrix (Fin k) (Fin k) ℂ) (j : Fin (2 * r + k + 1)) (hj : ∀ c, j ≠ pW k r c) :
    iota (r := r) A *ᵥ bvec j = bvec j := by
  unfold iota
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    EwT_bvec j hj]
  simp
theorem iota_UH {A : Matrix (Fin k) (Fin k) ℂ} (hA : Aᴴ * A = 1) : iota (r := r) A ∈ UH (Hpk k r) := by
  show (iota (r := r) A)ᴴ * Hpk k r * iota (r := r) A = Hpk k r
  rw [iota_conjT]
  unfold iota
  have h := EwT_Ew (k := k) (r := r)
  have hH := hpk_Ew (k := k) (r := r)
  have hH' := EwT_hpk (k := k) (r := r)
  set E := Ew k r
  set H := Hpk k r
  have q1 : E * Eᵀ * H = E * Eᵀ := by rw [Matrix.mul_assoc, hH']
  have q2 : H * (E * Eᵀ) = E * Eᵀ := by rw [← Matrix.mul_assoc, hH]
  have q3 : H * (E * A * Eᵀ) = E * A * Eᵀ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hH]
  have q4 : E * Aᴴ * Eᵀ * H = E * Aᴴ * Eᵀ := by rw [Matrix.mul_assoc, hH']
  have q5 : E * Eᵀ * (E * Eᵀ) = E * Eᵀ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, h, Matrix.one_mul]
  have q6 : E * Eᵀ * (E * A * Eᵀ) = E * A * Eᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, ← Matrix.mul_assoc Eᵀ, h, Matrix.one_mul, ← Matrix.mul_assoc]
  have q7 : E * Aᴴ * Eᵀ * (E * Eᵀ) = E * Aᴴ * Eᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, h, Matrix.one_mul]
  have q8 : E * Aᴴ * Eᵀ * (E * A * Eᵀ) = E * Eᵀ := by
    rw [Matrix.mul_assoc (E * Aᴴ), ← Matrix.mul_assoc Eᵀ, ← Matrix.mul_assoc Eᵀ, h, Matrix.one_mul]
    rw [← Matrix.mul_assoc (E * Aᴴ), Matrix.mul_assoc E, hA, Matrix.mul_one]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc] at *
  simp only [q1, q2, q3, q4, q5, q6, q7, q8]
  abel
abbrev SW (k r : ℕ) : Set (Mat k r) := UWset k r (wLast k r)
abbrev U1 (k : ℕ) : Set (Matrix (Fin k) (Fin k) ℂ) := UH (1 : Matrix (Fin k) (Fin k) ℂ)
theorem mem_unitaryGroupMatrixSet_iff {A : Matrix (Fin k) (Fin k) ℂ} : A ∈ U1 k ↔ Aᴴ * A = 1 := by
  show Aᴴ * 1 * A = 1 ↔ _
  rw [Matrix.mul_one]
theorem iota_mem {A : Matrix (Fin k) (Fin k) ℂ} (hA : A ∈ U1 k) : iota (r := r) A ∈ SW k r := by
  have hA' := mem_unitaryGroupMatrixSet_iff.1 hA
  refine ⟨iota_UH hA', fun a => ⟨iota_fix A _ fun c h => ?_, iota_fix A _ fun c h => ?_⟩, iota_fix A _ fun c h => ?_⟩
  · have := congrArg Fin.val h; simp [eI, pW] at this; omega
  · have := congrArg Fin.val h; simp [esI, pW] at this; have := a.isLt; have := c.isLt; omega
  · have := congrArg Fin.val h; simp [wI, pW] at this; have := c.isLt; omega
theorem nonW (i : Fin (2 * r + k + 1)) (hi : ∀ c, i ≠ pW k r c) :
    (∃ a : Fin r, i = eI k r a) ∨ (∃ a : Fin r, i = esI k r a) ∨ i = wI k r (Fin.last k) := by
  have := i.isLt
  by_cases h1 : i.val < r
  · exact Or.inl ⟨⟨i.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : i.val < r + k
    · exact absurd (Fin.ext (by simp [pW]; omega) : i = pW k r ⟨i.val - r, by omega⟩) (hi _)
    · by_cases h3 : i.val = r + k
      · exact Or.inr (Or.inr (Fin.ext (by simp [wI]; omega)))
      · exact Or.inr (Or.inl ⟨⟨2 * r + k - i.val, by omega⟩, Fin.ext (by simp [esI]; omega)⟩)
theorem tau_nonW (i : Fin (2 * r + k + 1)) (hi : ∀ c, i ≠ pW k r c) : ∀ c, HU.tau k r i ≠ pW k r c := by
  intro c h
  apply hi c
  rw [← HU.tau_tau i, h, tau_pW]
theorem fix_nonW {g : Mat k r} (hg : g ∈ SW k r) (j : Fin (2 * r + k + 1)) (hj : ∀ c, j ≠ pW k r c) :
    g *ᵥ bvec j = bvec j := by
  rcases nonW j hj with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · exact (hg.2.1 a).1
  · exact (hg.2.1 a).2
  · exact hg.2.2
theorem col_nonW {g : Mat k r} (hg : g ∈ SW k r) (i j : Fin (2 * r + k + 1)) (hj : ∀ c, j ≠ pW k r c) :
    g i j = if i = j then 1 else 0 := by
  have := congrFun (fix_nonW hg j hj) i
  rw [Matrix.mulVec, dotProduct] at this
  simpa [bvec, Pi.single_apply, eq_comm] using this
theorem row_nonW {g : Mat k r} (hg : g ∈ SW k r) (i j : Fin (2 * r + k + 1)) (hi : ∀ c, i ≠ pW k r c) :
    g i j = if i = j then 1 else 0 := by
  have hmW := tau_nonW i hi
  have hU : gᴴ * (Hpk k r * g) = Hpk k r := by rw [← Matrix.mul_assoc]; exact hg.1
  have e := congrFun (congrFun hU (HU.tau k r i)) j
  rw [Matrix.mul_apply, Finset.sum_eq_single (HU.tau k r i)] at e
  · rw [Matrix.conjTranspose_apply, col_nonW hg _ _ hmW, if_pos rfl, star_one, one_mul, HU.hpk_mul_apply,
      HU.tau_tau, HU.hpk_row, HU.tau_tau] at e
    have hs : HU.sgn k r (HU.tau k r i) ≠ 0 := by unfold HU.sgn; split_ifs <;> norm_num
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl] at e
      rw [if_pos rfl]
      exact mul_left_cancel₀ hs (e.trans (mul_one _).symm)
    · rw [if_neg (Ne.symm hij)] at e
      rw [if_neg hij]
      exact (mul_eq_zero.1 e).resolve_left hs
  · intro l _ hl
    rw [Matrix.conjTranspose_apply, col_nonW hg _ _ hmW, if_neg hl, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
end GlobalTheory.GaugeVolFixer
namespace GlobalTheory.GaugeVolFixer
open PI.RhsWLim PI.RhsWLim.W
variable {k r : ℕ}
theorem Ew_pW (c b : Fin k) : Ew k r (pW k r c) b = if c = b then 1 else 0 := by
  unfold Ew
  by_cases h : c = b
  · rw [if_pos (by rw [h]), if_pos h]
  · rw [if_neg (fun e => h (pW_inj e)), if_neg h]
theorem wEmbeddingConj_apply_wPositions (M : Matrix (Fin k) (Fin k) ℂ) (c d : Fin k) :
    (Ew k r * M * (Ew k r)ᵀ) (pW k r c) (pW k r d) = M c d := by
  rw [Matrix.mul_apply, Finset.sum_eq_single d]
  · rw [Matrix.transpose_apply, Ew_pW, if_pos rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single c]
    · rw [Ew_pW, if_pos rfl, one_mul]
    · intro b _ hb; rw [Ew_pW, if_neg (Ne.symm hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; rw [Matrix.transpose_apply, Ew_pW, if_neg (Ne.symm hb), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem EMET_out_row (M : Matrix (Fin k) (Fin k) ℂ) (i j : Fin (2 * r + k + 1)) (hi : ∀ c, i ≠ pW k r c) :
    (Ew k r * M * (Ew k r)ᵀ) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_zero (fun c _ => by simp [Ew, hi c]), zero_mul]
theorem EMET_out_col (M : Matrix (Fin k) (Fin k) ℂ) (i j : Fin (2 * r + k + 1)) (hj : ∀ c, j ≠ pW k r c) :
    (Ew k r * M * (Ew k r)ᵀ) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  simp [Ew, Matrix.transpose_apply, hj d]
theorem unitaryBlockEmbeddingAtWPositions_apply_wPositions (A : Matrix (Fin k) (Fin k) ℂ) (c d : Fin k) :
    iota (r := r) A (pW k r c) (pW k r d) = A c d := by
  unfold iota
  have h1 := wEmbeddingConj_apply_wPositions (r := r) (1 : Matrix (Fin k) (Fin k) ℂ) c d
  rw [Matrix.mul_one] at h1
  rw [Matrix.add_apply, Matrix.sub_apply, h1, wEmbeddingConj_apply_wPositions, Matrix.one_apply, Matrix.one_apply]
  by_cases h : c = d
  · subst h; simp
  · rw [if_neg (fun e => h (pW_inj e)), if_neg h]; ring
theorem iota_apply_out (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin (2 * r + k + 1))
    (h : (∀ c, i ≠ pW k r c) ∨ (∀ c, j ≠ pW k r c)) : iota (r := r) A i j = if i = j then 1 else 0 := by
  unfold iota
  have e1 : (Ew k r * (Ew k r)ᵀ) i j = 0 := by
    have := (show Ew k r * (Ew k r)ᵀ = Ew k r * (1 : Matrix (Fin k) (Fin k) ℂ) * (Ew k r)ᵀ by rw [Matrix.mul_one])
    rw [this]
    rcases h with h | h
    · exact EMET_out_row (1 : Matrix (Fin k) (Fin k) ℂ) i j h
    · exact EMET_out_col (1 : Matrix (Fin k) (Fin k) ℂ) i j h
  have e2 : (Ew k r * A * (Ew k r)ᵀ) i j = 0 := by
    rcases h with h | h
    · exact EMET_out_row A i j h
    · exact EMET_out_col A i j h
  rw [Matrix.add_apply, Matrix.sub_apply, e1, e2, Matrix.one_apply]; ring
def blk (g : Mat k r) : Matrix (Fin k) (Fin k) ℂ := (Ew k r)ᵀ * g * Ew k r
theorem blk_apply (g : Mat k r) (c d : Fin k) : blk g c d = g (pW k r c) (pW k r d) := by
  rw [blk, Matrix.mul_apply, Finset.sum_eq_single (pW k r d)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (pW k r c)]
    · simp [Ew]
    · intro b _ hb; simp [Ew, Matrix.transpose_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; simp [Ew, hb]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem blk_iota (A : Matrix (Fin k) (Fin k) ℂ) : blk (iota (r := r) A) = A := by
  ext c d; rw [blk_apply, unitaryBlockEmbeddingAtWPositions_apply_wPositions]
theorem eq_iota_blk {g : Mat k r}
    (h : ∀ i j, ((∀ c, i ≠ pW k r c) ∨ (∀ c, j ≠ pW k r c)) → g i j = if i = j then 1 else 0) :
    g = iota (r := r) (blk g) := by
  ext i j
  by_cases hi : ∃ c, i = pW k r c
  · obtain ⟨c, rfl⟩ := hi
    by_cases hj : ∃ d, j = pW k r d
    · obtain ⟨d, rfl⟩ := hj
      rw [unitaryBlockEmbeddingAtWPositions_apply_wPositions, blk_apply]
    · push_neg at hj
      rw [iota_apply_out _ _ _ (Or.inr hj), h _ _ (Or.inr hj)]
  · push_neg at hi
    rw [iota_apply_out _ _ _ (Or.inl hi), h _ _ (Or.inl hi)]
theorem out_SW {g : Mat k r} (hg : g ∈ SW k r) (i j : Fin (2 * r + k + 1))
    (h : (∀ c, i ≠ pW k r c) ∨ (∀ c, j ≠ pW k r c)) : g i j = if i = j then 1 else 0 := by
  rcases h with h | h
  · exact row_nonW hg i j h
  · exact col_nonW hg i j h
theorem blk_unitary {g : Mat k r} (hg : g ∈ SW k r) : blk g ∈ U1 k := by
  rw [mem_unitaryGroupMatrixSet_iff]
  set A := blk g
  have hgi : g = iota (r := r) A := eq_iota_blk (out_SW hg)
  have hUi : (iota (r := r) A)ᴴ * Hpk k r * iota (r := r) A = Hpk k r := hgi ▸ hg.1
  have hE := EwT_Ew (k := k) (r := r)
  have hIE : iota (r := r) A * Ew k r = Ew k r * A := by
    unfold iota
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (Ew k r) (Ew k r)ᵀ, hE, Matrix.mul_one,
      Matrix.mul_assoc (Ew k r * A), hE, Matrix.mul_one, sub_self, zero_add]
  have hEI : (Ew k r)ᵀ * (iota (r := r) A)ᴴ = Aᴴ * (Ew k r)ᵀ := by
    have := congrArg Matrix.conjTranspose hIE
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Ew_conjT] at this
    exact this
  have key : (Ew k r)ᵀ * ((iota (r := r) A)ᴴ * Hpk k r * iota (r := r) A) * Ew k r = Aᴴ * A := by
    calc (Ew k r)ᵀ * ((iota (r := r) A)ᴴ * Hpk k r * iota (r := r) A) * Ew k r
        = ((Ew k r)ᵀ * (iota (r := r) A)ᴴ) * Hpk k r * (iota (r := r) A * Ew k r) := by
          simp only [Matrix.mul_assoc]
      _ = (Aᴴ * (Ew k r)ᵀ) * Hpk k r * (Ew k r * A) := by rw [hEI, hIE]
      _ = Aᴴ * ((Ew k r)ᵀ * Hpk k r * Ew k r) * A := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [EwT_hpk, hE, Matrix.mul_one]
  rw [← key, hUi, EwT_hpk, hE]
def cE (k r : ℕ) : Matrix (Fin k) (Fin k) ℂ →ₗ[ℝ] Mat k r where
  toFun Y := Ew k r * Y * (Ew k r)ᵀ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, Matrix.mul_smul, Matrix.smul_mul]
theorem cE_apply (Y : Matrix (Fin k) (Fin k) ℂ) : cE k r Y = Ew k r * Y * (Ew k r)ᵀ := rfl
theorem blk_cE (Y : Matrix (Fin k) (Fin k) ℂ) : blk (cE k r Y) = Y := by
  ext c d; rw [blk_apply, cE_apply, wEmbeddingConj_apply_wPositions]
theorem cE_pow (Y : Matrix (Fin k) (Fin k) ℂ) (m : ℕ) :
    (cE k r Y) ^ m = Ew k r * Y ^ m * (Ew k r)ᵀ + (if m = 0 then 1 - Ew k r * (Ew k r)ᵀ else 0) := by
  have h := EwT_Ew (k := k) (r := r)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, if_neg (Nat.succ_ne_zero m), add_zero, cE_apply, Matrix.add_mul]
    have e1 : Ew k r * Y ^ m * (Ew k r)ᵀ * (Ew k r * Y * (Ew k r)ᵀ) = Ew k r * Y ^ (m + 1) * (Ew k r)ᵀ := by
      rw [Matrix.mul_assoc (Ew k r * Y ^ m), ← Matrix.mul_assoc (Ew k r)ᵀ, ← Matrix.mul_assoc (Ew k r)ᵀ, h,
        Matrix.one_mul, pow_succ]
      simp only [Matrix.mul_assoc]
    have hh : ∀ X : Matrix (Fin k) (Fin (2 * r + k + 1)) ℂ, (Ew k r)ᵀ * (Ew k r * X) = X := fun X => by
      rw [← Matrix.mul_assoc, h, Matrix.one_mul]
    have e2 : (if m = 0 then 1 - Ew k r * (Ew k r)ᵀ else 0) * (Ew k r * Y * (Ew k r)ᵀ) = 0 := by
      split_ifs
      · simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hh, sub_self]
      · rw [Matrix.zero_mul]
    rw [e1, e2, add_zero]
theorem exp_cE (Y : Matrix (Fin k) (Fin k) ℂ) : NormedSpace.exp (cE k r Y) = iota (r := r) (NormedSpace.exp Y) := by
  letI : SeminormedRing (Matrix (Fin k) (Fin k) ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix (Fin k) (Fin k) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin k) (Fin k) ℂ) := Matrix.linftyOpNormedAlgebra
  letI : SeminormedRing (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) := Matrix.linftyOpNormedAlgebra
  let L0 : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
    { toFun := fun M => Ew k r * M * (Ew k r)ᵀ
      map_add' := fun M N => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  let L : Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
    LinearMap.toContinuousLinearMap L0
  have hL : ∀ M, L M = Ew k r * M * (Ew k r)ᵀ := fun M => rfl
  set Q : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ := 1 - Ew k r * (Ew k r)ᵀ with hQ
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℂ) Y
  simp_rw [cE_pow, smul_add]
  have hs1 : Summable fun m : ℕ => ((m.factorial : ℂ)⁻¹) • (Ew k r * Y ^ m * (Ew k r)ᵀ) := by
    have := (L.summable hs)
    simpa [hL, Matrix.mul_smul, Matrix.smul_mul] using this
  have hs2 : Summable fun m : ℕ => ((m.factorial : ℂ)⁻¹) • (if m = 0 then Q else 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
    rw [Finset.mem_singleton] at hm
    rw [if_neg hm, smul_zero]
  rw [hs1.tsum_add hs2]
  have t2 : ∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • (if m = 0 then Q else 0) = Q := by
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; rw [if_neg hm, smul_zero]
  have t1 : ∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • (Ew k r * Y ^ m * (Ew k r)ᵀ) =
      Ew k r * (∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • Y ^ m) * (Ew k r)ᵀ := by
    rw [← hL, L.map_tsum hs]
    refine tsum_congr fun m => ?_
    rw [map_smul, hL]
  rw [t1, t2, hQ]
  unfold iota
  abel
theorem entry_zero_of_const {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) (c : ℂ)
    (h : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • X) i j = c) : X i j = 0 := by
  letI : SeminormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedAlgebra
  have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X)) (NormedSpace.exp ((0 : ℝ) • X) * X) 0 :=
    hasDerivAt_exp_smul_const X 0
  let L : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  have h2 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : (L ∘ fun u : ℝ => NormedSpace.exp (u • X)) = fun _ => c := by
    funext u
    have hu : (u • X) = ((u : ℂ) • X) := (Complex.coe_smul u X).symm
    simp only [Function.comp, hu]
    exact h u
  rw [h3] at h2
  have h4 := h2.unique (hasDerivAt_const (0 : ℝ) c)
  have h5 : (NormedSpace.exp ((0 : ℝ) • X) * X) i j = 0 := h4
  simpa using h5
theorem smul_cE (t : ℝ) (Y : Matrix (Fin k) (Fin k) ℂ) : (t : ℂ) • cE k r Y = cE k r ((t : ℂ) • Y) := by
  rw [cE_apply, cE_apply, Matrix.mul_smul, Matrix.smul_mul]
theorem lieOf_SW : lieOf (SW k r) = cE k r '' lieOf (U1 k) := by
  ext Z
  constructor
  · intro hZ
    have hout : ∀ i j, ((∀ c, i ≠ pW k r c) ∨ (∀ c, j ≠ pW k r c)) → Z i j = 0 := fun i j h =>
      entry_zero_of_const Z i j (if i = j then 1 else 0) fun t => out_SW (hZ t) i j h
    have hZY : cE k r (blk Z) = Z := by
      ext i j
      rw [cE_apply]
      by_cases hi : ∃ c, i = pW k r c
      · obtain ⟨c, rfl⟩ := hi
        by_cases hj : ∃ d, j = pW k r d
        · obtain ⟨d, rfl⟩ := hj
          rw [wEmbeddingConj_apply_wPositions, blk_apply]
        · push_neg at hj
          rw [EMET_out_col _ _ _ hj, hout _ _ (Or.inr hj)]
      · push_neg at hi
        rw [EMET_out_row _ _ _ hi, hout _ _ (Or.inl hi)]
    refine ⟨blk Z, fun t => ?_, hZY⟩
    have h1 := blk_unitary (hZ t)
    rwa [← hZY, smul_cE, exp_cE, blk_iota] at h1
  · rintro ⟨Y, hY, rfl⟩ t
    rw [smul_cE, exp_cE]
    exact iota_mem (hY t)
end GlobalTheory.GaugeVolFixer
namespace GlobalTheory.GaugeVolFixer
open PI.RhsWLim PI.RhsWLim.W
variable {k r : ℕ}
def RLm (m : ℕ) : Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin m × Bool) where
  toFun X := (WithLp.equiv 2 _).symm (realifyFun X)
  map_add' X Y := by
    ext p
    rcases p with ⟨i, j, b⟩
    cases b <;> simp [realifyFun]
  map_smul' c X := by
    ext p
    rcases p with ⟨i, j, b⟩
    cases b <;> simp [realifyFun]
def ULm (m : ℕ) : EuclideanSpace ℝ (Fin m × Fin m × Bool) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ where
  toFun := unrealify
  map_add' x y := by ext i j; apply Complex.ext <;> simp [unrealify]
  map_smul' c x := by ext i j; apply Complex.ext <;> simp [unrealify]
theorem unrealify_RLm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : unrealify (RLm m X) = X := by
  ext i j
  apply Complex.ext <;> simp [unrealify, RLm, realifyFun]
theorem RLm_unrealify {m : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin m × Bool)) : RLm m (unrealify x) = x := by
  ext p
  rcases p with ⟨i, j, b⟩
  cases b <;> simp [unrealify, RLm, realifyFun]
theorem norm_sq_RLm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : ‖RLm m X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, Complex.sq_norm, Complex.normSq_apply]
  simp [RLm, realifyFun, sq]
  ring
def Lc (k r : ℕ) : EuclideanSpace ℝ (Fin k × Fin k × Bool) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool) :=
  RLm (2 * r + k + 1) ∘ₗ cE k r ∘ₗ ULm k
theorem Lc_apply (x : EuclideanSpace ℝ (Fin k × Fin k × Bool)) :
    Lc k r x = RLm (2 * r + k + 1) (cE k r (unrealify x)) := rfl
theorem sum_eq_sum_wPositions (f : Fin (2 * r + k + 1) → ℝ) (hf : ∀ i, (∀ c, i ≠ pW k r c) → f i = 0) :
    ∑ i, f i = ∑ c, f (pW k r c) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (pW k r))) (fun i _ hi => hf i (fun c h => hi
    (Finset.mem_image.2 ⟨c, Finset.mem_univ _, h.symm⟩))), Finset.sum_image (fun a _ b _ h => pW_inj h)]
theorem norm_Lc (x : EuclideanSpace ℝ (Fin k × Fin k × Bool)) : ‖Lc k r x‖ = ‖x‖ := by
  set Y := unrealify x
  have h1 := norm_sq_RLm (cE k r Y)
  have h2 := norm_sq_RLm Y
  rw [RLm_unrealify] at h2
  have e : ∑ i, ∑ j, ‖cE k r Y i j‖ ^ 2 = ∑ c, ∑ d, ‖Y c d‖ ^ 2 := by
    rw [sum_eq_sum_wPositions (fun i => ∑ j, ‖cE k r Y i j‖ ^ 2) (fun i hi => Finset.sum_eq_zero fun j _ => by
      rw [cE_apply, EMET_out_row Y i j hi, norm_zero]; ring)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_eq_sum_wPositions (fun j => ‖cE k r Y (pW k r c) j‖ ^ 2) (fun j hj => by rw [cE_apply, EMET_out_col Y _ j hj, norm_zero]; ring)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [cE_apply, wEmbeddingConj_apply_wPositions]
  rw [e, ← h2] at h1
  rw [Lc_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
theorem Lc_inj : Function.Injective (Lc k r) := by
  intro x y h
  rw [Lc_apply, Lc_apply] at h
  have h1 := congrArg unrealify h
  rw [unrealify_RLm, unrealify_RLm] at h1
  have h2 := congrArg blk h1
  rw [blk_cE, blk_cE] at h2
  rw [← RLm_unrealify x, ← RLm_unrealify y, h2]
theorem lieE_SW : lieE (SW k r) = (lieE (U1 k)).map (Lc k r) := by
  unfold lieE
  rw [lieOf_SW, Submodule.map_span, Set.image_image, Set.image_image]
  congr 1
def isoE (k r : ℕ) : lieE (U1 k) ≃ₗ[ℝ] lieE (SW k r) :=
  (Submodule.equivMapOfInjective (Lc k r) Lc_inj (lieE (U1 k))).trans (LinearEquiv.ofEq _ _ lieE_SW.symm)
theorem isoE_coe (x : lieE (U1 k)) :
    ((isoE k r x : lieE (SW k r)) : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool)) =
      Lc k r (x : EuclideanSpace ℝ (Fin k × Fin k × Bool)) := rfl
theorem norm_isoE (x : lieE (U1 k)) : ‖isoE k r x‖ = ‖x‖ := by
  change ‖((isoE k r x : lieE (SW k r)) : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool))‖ =
    ‖(x : EuclideanSpace ℝ (Fin k × Fin k × Bool))‖
  rw [isoE_coe, norm_Lc]
def isoL (k r : ℕ) : lieE (U1 k) ≃ₗᵢ[ℝ] lieE (SW k r) :=
  { isoE k r with norm_map' := norm_isoE }
def iM (k r : ℕ) (x : PI.MtM k) : Mt k r := iota (r := r) (Matrix.of x)
def bM (k r : ℕ) (y : Mt k r) : PI.MtM k := blk (Matrix.of y)
def eS (k : ℕ) (ρ : ℝ) : Set (PI.MtM k) :=
  (fun X : lieE (U1 k) => Matrix.of.symm (NormedSpace.exp (unrealify (X : EuclideanSpace ℝ (Fin k × Fin k × Bool))))) ''
    Metric.ball 0 ρ
end GlobalTheory.GaugeVolFixer


