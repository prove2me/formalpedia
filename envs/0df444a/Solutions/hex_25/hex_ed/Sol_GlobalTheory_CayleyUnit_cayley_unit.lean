-- Prove2me | solution 1 for GlobalTheory.CayleyUnit.cayley_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:22:55.044798+00:00
-- url     : https://prove2.me/submissions/67366b7e-b938-4e55-960b-3424b47aa469

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_63.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElement
import Theorems.hex_25.hex_5f.Thm_P2M_GlobalTheory_CayleyUnit_cT_mul___84c5590e98bb
import Theorems.hex_51.hex_23.Thm_P2M_GlobalTheory_CayleyUnit_cT_one___cbc3d997a836
import Theorems.hex_23.hex_81.Thm_P2M_GlobalTheory_CayleyUnit_cT_add___18508f029ae8
import Theorems.hex_03.hex_dc.Thm_P2M_GlobalTheory_CayleyUnit_cT_sub___6084541a4493
import Theorems.hex_48.hex_83.Thm_P2M_GlobalTheory_CayleyUnit_cT_smul___05559f981ef5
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
open Matrix
open GlobalTheory GlobalTheory.CayleyUnit
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.CayleyUnit
theorem _root_.solution : ∀ {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (τ : R →+* R)
    (H X : Matrix n n R) (p w : R) (k : ℕ), (∀ a, τ (τ a) = a) → τ p = p → w + τ w = 1 →
    (∀ s, IsUnit (1 + p * s)) → 1 ≤ k → Formalism.UG.cT τ X * H + H * X = 0 →
    ∃ g X' D : Matrix n n R, Formalism.UG.cT τ g * H * g = H ∧ g = 1 + p ^ k • X' ∧ X' = X + p • D := by
  intro R _ n _ _ τ H X p w k hτ hp hw hu hk hX
  set Z : Matrix n n R := p ^ k • X with hZ
  set B : Matrix n n R := 1 + w • Z with hB
  set C : Matrix n n R := 1 - τ w • Z with hC

  have hdet : IsUnit C.det := by
    let f := Ideal.Quotient.mk (Ideal.span {p})
    have hf : C.map f = 1 := by
      have hp0 : f p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p)
      ext i j
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [hC, hZ, Matrix.map_apply, Matrix.one_apply, hp0, pow_succ]
    have h1 : f C.det = f 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hf, Matrix.det_one, map_one]
    rw [Ideal.Quotient.eq] at h1
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h1
    have : C.det = 1 + p * s := by rw [mul_comm, hs]; ring
    rw [this]; exact hu s
  have hCi : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hdet
  have hCi' : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hdet
  have hXs : Formalism.UG.cT τ X * H = -(H * X) := eq_neg_of_add_eq_zero_left hX
  have hZs : Formalism.UG.cT τ Z * H = -(H * Z) := by
    rw [hZ, cT_smul'', map_pow, hp, Matrix.smul_mul, hXs, Matrix.mul_smul, smul_neg]
  have hBH : Formalism.UG.cT τ B * H = H * C := by
    rw [hB, hC, cT_add'', cT_one'', cT_smul'', Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hZs,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, smul_neg, sub_eq_add_neg, hZ, Matrix.mul_smul,
      Matrix.mul_smul]
  have hCH : Formalism.UG.cT τ C * H = H * B := by
    rw [hB, hC, cT_sub'', cT_one'', cT_smul'', hτ, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hZs,
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, smul_neg, sub_neg_eq_add, hZ, Matrix.mul_smul,
      Matrix.mul_smul]
  have hcomm : B * C = C * B := by
    have hc : Commute (w • Z) (τ w • Z) := ((Commute.refl Z).smul_left w).smul_right (τ w)
    have : Commute B C :=
      (Commute.one_left C).add_left ((Commute.one_right (w • Z)).sub_right hc)
    exact this.eq
  refine ⟨B * C⁻¹, X * C⁻¹, p ^ (k - 1) • (τ w • (X * C⁻¹ * X)), ?_, ?_, ?_⟩
  · rw [cT_mul'', Matrix.mul_assoc (Formalism.UG.cT τ C⁻¹), hBH, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc C B, ← hcomm, Matrix.mul_assoc B, hCi, Matrix.mul_one,
      ← hCH, ← Matrix.mul_assoc, ← cT_mul'', hCi, cT_one'', Matrix.one_mul]
  · have hBC : B = C + Z := by
      have e : w • Z = Z - τ w • Z := by rw [eq_sub_iff_add_eq, ← add_smul, hw, one_smul]
      rw [hB, hC, e]; abel
    rw [hBC, Matrix.add_mul, hCi, hZ, Matrix.smul_mul]
  · have h1 : C⁻¹ = 1 + C⁻¹ * (τ w • Z) := by
      have : C⁻¹ * C = C⁻¹ - C⁻¹ * (τ w • Z) := by rw [hC, Matrix.mul_sub, Matrix.mul_one]
      rw [hCi'] at this
      rw [this]; abel
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    conv_lhs => rw [h1]
    rw [Matrix.mul_add, Matrix.mul_one, hZ, Nat.add_sub_cancel, smul_smul, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul, ← Matrix.mul_assoc, smul_smul, pow_succ]
    congr 1
    rw [show τ w * (p ^ k' * p) = p * p ^ k' * τ w by ring]
end GlobalTheory.CayleyUnit
