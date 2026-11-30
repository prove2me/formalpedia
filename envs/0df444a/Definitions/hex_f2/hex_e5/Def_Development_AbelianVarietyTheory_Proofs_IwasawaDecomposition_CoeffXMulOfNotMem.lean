-- Prove2me | Definitions.hex_f2.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffXMulOfNotMem
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffXMulOfNotMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:34:04.144226+00:00
-- url     : https://prove2.me/theorems/f2e5b1f7-db62-5819-be95-474db8deeba6
-- title:
--   Coeff XMul Of Not Mem
-- statement:
--   Definitions and structural lemmas for Coeff XMul Of Not Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffXMulOfNotMem.lean

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquations
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetOneSubConjTransposeMulContractions
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
import Theorems.hex_95.hex_85.Thm_GlobalTheory_Oscillator_mfact_add_single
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
attribute [local simp] GlobalTheory.FockSeq.diag_apply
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
open Matrix MvPowerSeries GlobalTheory.FockSeq
namespace GlobalTheory.GaussInner
variable {σ : Type} [DecidableEq σ]
theorem coeff_X_mul_add (l : σ) (E : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    coeff (β + Finsupp.single l 1) (X l * E) = coeff β E := by
  rw [X_def, add_comm, coeff_add_monomial_mul, one_mul]
theorem coeff_X_mul_of_notMem (l : σ) (E : MvPowerSeries σ ℂ) {α : σ →₀ ℕ}
    (h : α ∉ Set.range fun β : σ →₀ ℕ => β + Finsupp.single l 1) : α l = 0 ∧ coeff α (X l * E) = 0 := by
  have h' : ¬ Finsupp.single l 1 ≤ α := fun hle => h ⟨_, tsub_add_cancel_of_le hle⟩
  refine ⟨by rw [Finsupp.single_le_iff] at h'; omega, ?_⟩
  rw [X_def, coeff_monomial_mul, if_neg h']
def dil (σ : Type) : Submodule ℂ (MvPowerSeries σ ℂ) where
  carrier := {E | ∀ r : ℝ, 0 ≤ r → r < 1 →
    Summable fun α : σ →₀ ℕ => r ^ α.degree * ((mfact α : ℝ) * ‖coeff α E‖ ^ 2)}
  zero_mem' r _ _ := by simp
  add_mem' {E E'} h h' r h0 h1 := by
    refine .of_nonneg_of_le (fun α => by positivity) (fun α => ?_) (((h r h0 h1).add (h' r h0 h1)).mul_left 2)
    rw [map_add, ← mul_add, ← mul_add, mul_left_comm 2, mul_left_comm 2]
    gcongr
    nlinarith [norm_add_le (coeff α E) (coeff α E'), norm_nonneg (coeff α E + coeff α E'),
      sq_nonneg (‖coeff α E‖ - ‖coeff α E'‖)]
  smul_mem' c E h r h0 h1 := by
    refine ((h r h0 h1).mul_left (‖c‖ ^ 2)).congr fun α => ?_
    rw [coeff_smul, norm_mul]; ring
theorem X_mul_mem {E : MvPowerSeries σ ℂ} (h : E ∈ dil σ) (l : σ) : X l * E ∈ dil σ := by
  intro r h0 h1
  have hρ0 := Real.sqrt_nonneg r
  have hρ1 : √r < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using h1)
  obtain ⟨C, hC⟩ := (tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1).bddAbove_range
  rw [← (add_left_injective (Finsupp.single l 1)).summable_iff
    fun α hα => by simp [(coeff_X_mul_of_notMem l E hα).2]]
  refine .of_nonneg_of_le (fun α => by dsimp; positivity) (fun β => ?_) ((h _ hρ0 hρ1).mul_left C)
  have h2 : ((β.degree + 1 : ℕ) : ℝ) * √r ^ (β.degree + 1) ≤ C := hC ⟨_, rfl⟩
  have h3 : (β l : ℝ) ≤ β.degree := Nat.cast_le.2 (Finsupp.le_degree l β)
  have h4 : r ^ (β.degree + 1) = √r ^ (β.degree + 1) * √r ^ (β.degree + 1) := by
    rw [← mul_pow, Real.mul_self_sqrt h0]
  have h5 : √r ^ (β.degree + 1) ≤ √r ^ β.degree := pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ _)
  simp only [Function.comp, coeff_X_mul_add, map_add, Finsupp.degree_single, Oscillator.mfact_add_single, h4]
  push_cast at h2 ⊢
  calc _ = (((β l : ℝ) + 1) * √r ^ (β.degree + 1)) *
        (√r ^ (β.degree + 1) * ((mfact β : ℝ) * ‖coeff β E‖ ^ 2)) := by ring
    _ ≤ (((β.degree : ℝ) + 1) * √r ^ (β.degree + 1)) *
        (√r ^ β.degree * ((mfact β : ℝ) * ‖coeff β E‖ ^ 2)) := by gcongr
    _ ≤ _ := by gcongr
def mulX (l : σ) : dil σ →ₗ[ℂ] dil σ := (LinearMap.mulLeft ℂ (X l)).restrict fun _ h => X_mul_mem h l
@[simp] theorem coe_mulX (l : σ) (E : dil σ) : (mulX l E : MvPowerSeries σ ℂ) = X l * (E : MvPowerSeries σ ℂ) := rfl
def term (t : ℝ) (E E' : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) : ℂ :=
  (t : ℂ) ^ α.degree * ((mfact α : ℂ) * coeff α E * coeff α E')
omit [DecidableEq σ] in

theorem norm_term_le {t : ℝ} (ht : 0 ≤ t) (E E' : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    ‖term t E E' α‖ ≤ t ^ α.degree * ((mfact α : ℝ) * ‖coeff α E‖ ^ 2) +
      t ^ α.degree * ((mfact α : ℝ) * ‖coeff α E'‖ ^ 2) := by
  rw [term, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
    Complex.norm_natCast, ← mul_add, ← mul_add, mul_assoc]
  gcongr
  nlinarith [sq_nonneg (‖coeff α E‖ - ‖coeff α E'‖), norm_nonneg (coeff α E), norm_nonneg (coeff α E')]
omit [DecidableEq σ] in

theorem summable_norm_term {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (E E' : dil σ) :
    Summable fun α => ‖term t E.1 E'.1 α‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le ht.1.le _ _)
    ((E.2 t ht.1.le ht.2).add (E'.2 t ht.1.le ht.2))
def pr {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : dil σ →ₗ[ℂ] dil σ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun E E' => ∑' α, term t E.1 E'.1 α)
    (fun E₁ E₂ E' => by
      rw [← (summable_norm_term ht E₁ E').of_norm.tsum_add (summable_norm_term ht E₂ E').of_norm]
      exact tsum_congr fun α => by simp only [term, Submodule.coe_add, map_add]; ring)
    (fun c E E' => by
      rw [smul_eq_mul, ← tsum_mul_left]
      exact tsum_congr fun α => by simp only [term, Submodule.coe_smul, coeff_smul]; ring)
    (fun E E₁ E₂ => by
      rw [← (summable_norm_term ht E E₁).of_norm.tsum_add (summable_norm_term ht E E₂).of_norm]
      exact tsum_congr fun α => by simp only [term, Submodule.coe_add, map_add]; ring)
    (fun c E E' => by
      rw [smul_eq_mul, ← tsum_mul_left]
      exact tsum_congr fun α => by simp only [term, Submodule.coe_smul, coeff_smul]; ring)
variable {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
def IsPDer (l : σ) (E D : MvPowerSeries σ ℂ) : Prop :=
  ∀ α : σ →₀ ℕ, ((α l : ℂ) + 1) * coeff (α + Finsupp.single l 1) E = coeff α D
variable [Fintype σ]
end GlobalTheory.GaussInner


