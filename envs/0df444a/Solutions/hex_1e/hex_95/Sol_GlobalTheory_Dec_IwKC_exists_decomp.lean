-- Prove2me | solution 1 for GlobalTheory.Dec.IwKC.exists_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:55:05.003598+00:00
-- url     : https://prove2.me/submissions/4602726d-4bf8-493e-9543-4093cbae7ee9

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
import Theorems.hex_c0.hex_e3.Thm_GlobalTheory_Dec_IwKC_isUnit_iff_lo
import Theorems.hex_18.hex_ea.Thm_GlobalTheory_Dec_IwKC_chol_unique
import Theorems.hex_a4.hex_3f.Thm_GlobalTheory_Dec_IwKC_exists_chol
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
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
theorem _root_.solution (ε : Fin n → Bool) {y : Matrix (Fin n) (Fin n) ℂ} (hy : y ∈ KC ε) :
    ∃ k b : Matrix (Fin n) (Fin n) ℂ, k ∈ Kset ε ∧ b ∈ KC ε ∧ IsLo b ∧ (∀ l, 0 < b l l) ∧ y = k * b := by
  obtain ⟨hyu, hyJ⟩ := hy
  obtain ⟨b, hb, hp, hbg⟩ := exists_chol hyu
  have hbd : IsUnit b.det :=
    (Matrix.isUnit_iff_isUnit_det b).mp ((isUnit_iff_lo hb).2 fun i => (hp i).ne')
  have hJJ : Jm ε * Jm ε = 1 := Jm_mul_self ε
  have hJh : (Jm ε)ᴴ = Jm ε := Jm_conjTranspose ε
  let s : Fin n → ℂ := fun a => if ε a then 1 else -1
  have hJ : Jm ε = Matrix.diagonal s := rfl
  have hs : ∀ a, s a * s a = 1 := fun a => by by_cases h : ε a <;> simp [s, h]

  have hc : IsLo (Jm ε * b * Jm ε) := by
    intro i j hij
    rw [hJ, Matrix.mul_diagonal, Matrix.diagonal_mul, hb i j hij, mul_zero, zero_mul]
  have hcd : ∀ l, (Jm ε * b * Jm ε) l l = b l l := by
    intro l
    rw [hJ, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (s l), mul_assoc, hs, mul_one]
  have hyJh : Jm ε * yᴴ = yᴴ * Jm ε := by
    have e := congrArg Matrix.conjTranspose hyJ
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJh] at e
  have hcg : (Jm ε * b * Jm ε)ᴴ * (Jm ε * b * Jm ε) = bᴴ * b := by
    simp only [Matrix.conjTranspose_mul, hJh, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Jm ε) (Jm ε), hJJ, Matrix.one_mul, ← Matrix.mul_assoc bᴴ b, hbg,
      Matrix.mul_assoc yᴴ, hyJ, ← Matrix.mul_assoc yᴴ, ← hyJh, Matrix.mul_assoc (Jm ε) yᴴ,
      ← Matrix.mul_assoc (Jm ε) (Jm ε), hJJ, Matrix.one_mul]
  have hbc : b = Jm ε * b * Jm ε :=
    chol_unique hb hc hp (fun l => by rw [hcd]; exact hp l) hcg.symm
  have hbJ : b * Jm ε = Jm ε * b := by
    calc b * Jm ε = Jm ε * b * Jm ε * Jm ε := by rw [← hbc]
      _ = Jm ε * b := by rw [Matrix.mul_assoc _ (Jm ε), hJJ, Matrix.mul_one]
  have hbiJ : b⁻¹ * Jm ε = Jm ε * b⁻¹ := by
    have e : b⁻¹ * (b * Jm ε) * b⁻¹ = b⁻¹ * (Jm ε * b) * b⁻¹ := by rw [hbJ]
    rw [← Matrix.mul_assoc b⁻¹ b, Matrix.nonsing_inv_mul _ hbd, Matrix.one_mul,
      Matrix.mul_assoc b⁻¹, Matrix.mul_assoc (Jm ε), Matrix.mul_nonsing_inv _ hbd,
      Matrix.mul_one] at e
    exact e.symm
  refine ⟨y * b⁻¹, b, ⟨?_, ?_⟩, ⟨(Matrix.isUnit_iff_isUnit_det b).mpr hbd, hbJ⟩, hb, hp, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc yᴴ, ← hbg, Matrix.mul_assoc bᴴ,
      Matrix.mul_nonsing_inv _ hbd, Matrix.mul_one, ← Matrix.conjTranspose_mul,
      Matrix.mul_nonsing_inv _ hbd, Matrix.conjTranspose_one]
  · rw [Matrix.mul_assoc, hbiJ, ← Matrix.mul_assoc, hyJ, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hbd, Matrix.mul_one]
end GlobalTheory.Dec.IwKC
