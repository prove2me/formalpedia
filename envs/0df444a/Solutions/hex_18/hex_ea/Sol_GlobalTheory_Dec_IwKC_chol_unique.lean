-- Prove2me | solution 1 for GlobalTheory.Dec.IwKC.chol_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:39:02.395814+00:00
-- url     : https://prove2.me/submissions/63eb9129-509a-431f-b09e-9ddedcbb6532

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
import Theorems.hex_90.hex_f7.Thm_GlobalTheory_Dec_IwKC_diag_mul_lo
import Theorems.hex_58.hex_7a.Thm_GlobalTheory_Dec_IwKC_lo_mul
import Theorems.hex_08.hex_40.Thm_GlobalTheory_Dec_IwKC_lo_inv
import Theorems.hex_c0.hex_e3.Thm_GlobalTheory_Dec_IwKC_isUnit_iff_lo
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Matrix Formalism.REAL
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.IwKC
variable {n : ℕ}
namespace GlobalTheory.Dec.IwKC
theorem _root_.solution {b b' : Matrix (Fin n) (Fin n) ℂ} (hb : IsLo b) (hb' : IsLo b')
    (hp : ∀ i, 0 < b i i) (hp' : ∀ i, 0 < b' i i) (h : bᴴ * b = b'ᴴ * b') : b = b' := by
  have hu : IsUnit b.det :=
    (Matrix.isUnit_iff_isUnit_det b).mp ((isUnit_iff_lo hb).2 fun i => (hp i).ne')
  have hu' : IsUnit b'.det :=
    (Matrix.isUnit_iff_isUnit_det b').mp ((isUnit_iff_lo hb').2 fun i => (hp' i).ne')
  have hbi : IsLo b⁻¹ := lo_inv hb ((Matrix.isUnit_iff_isUnit_det b).mpr hu)
  have hbi' : IsLo b'⁻¹ := lo_inv hb' ((Matrix.isUnit_iff_isUnit_det b').mpr hu')

  have hCl : IsLo (b' * b⁻¹) := lo_mul hb' hbi
  have hEl : IsLo (b * b'⁻¹) := lo_mul hb hbi'
  have hCE : b' * b⁻¹ = (b * b'⁻¹)ᴴ := by
    have h2 : (b'⁻¹)ᴴ * (b'ᴴ * b') * b⁻¹ = (b'⁻¹)ᴴ * (bᴴ * b) * b⁻¹ := by rw [h]
    have hl : (b'⁻¹)ᴴ * (b'ᴴ * b') * b⁻¹ = b' * b⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hu',
        Matrix.conjTranspose_one, Matrix.one_mul]
    have hr : (b'⁻¹)ᴴ * (bᴴ * b) * b⁻¹ = (b * b'⁻¹)ᴴ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
        Matrix.conjTranspose_mul]
    rw [← hl, h2, hr]
  have hinv : ∀ i, b⁻¹ i i * b i i = 1 := fun i => by
    rw [← diag_mul_lo hbi hb i, Matrix.nonsing_inv_mul _ hu, Matrix.one_apply_eq]
  have hinv' : ∀ i, b'⁻¹ i i * b' i i = 1 := fun i => by
    rw [← diag_mul_lo hbi' hb' i, Matrix.nonsing_inv_mul _ hu', Matrix.one_apply_eq]
  have hC1 : b' * b⁻¹ = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hCl i j hij, Matrix.one_apply_ne hij.ne]
    · have e1 : (b' * b⁻¹) i i = b' i i * b⁻¹ i i := diag_mul_lo hb' hbi i
      have e2 : (b' * b⁻¹) i i = star (b i i * b'⁻¹ i i) := by
        rw [hCE, Matrix.conjTranspose_apply, diag_mul_lo hb hbi' i]
      obtain ⟨r, hr, hx⟩ : ∃ r : ℝ, 0 < r ∧ b i i = r := by
        obtain ⟨h1, h2⟩ := Complex.pos_iff.mp (hp i)
        exact ⟨(b i i).re, h1, Complex.ext (by simp) (by simp [← h2])⟩
      obtain ⟨r', hr', hx'⟩ : ∃ r : ℝ, 0 < r ∧ b' i i = r := by
        obtain ⟨h1, h2⟩ := Complex.pos_iff.mp (hp' i)
        exact ⟨(b' i i).re, h1, Complex.ext (by simp) (by simp [← h2])⟩
      have hu1 : b⁻¹ i i = ((r⁻¹ : ℝ) : ℂ) := by
        rw [eq_inv_of_mul_eq_one_left (hinv i), hx, Complex.ofReal_inv]
      have hu1' : b'⁻¹ i i = ((r'⁻¹ : ℝ) : ℂ) := by
        rw [eq_inv_of_mul_eq_one_left (hinv' i), hx', Complex.ofReal_inv]
      rw [hx', hu1] at e1
      rw [hx, hu1'] at e2
      have key : r' * r⁻¹ = r * r'⁻¹ := by
        have e3 := e1.symm.trans e2
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal] at e3
        exact_mod_cast e3
      have hsq : r' * r' = r * r := by
        field_simp at key
        nlinarith [key]
      have hrr : r' = r := by
        rcases mul_self_eq_mul_self_iff.mp hsq with h3 | h3
        · exact h3
        · linarith
      rw [e1, hrr, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one,
        Matrix.one_apply_eq]
    · rw [hCE, Matrix.conjTranspose_apply, hEl j i hij, star_zero, Matrix.one_apply_ne hij.ne']
  calc b = 1 * b := (Matrix.one_mul b).symm
    _ = b' * b⁻¹ * b := by rw [hC1]
    _ = b' := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
end GlobalTheory.Dec.IwKC
