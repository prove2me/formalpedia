-- Prove2me | solution 1 for GlobalTheory.RealIwasawa.exists_unip_mul_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:48:06.677276+00:00
-- url     : https://prove2.me/submissions/af6d7dd9-fcd1-4961-bab7-0f4e356f413e

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RealIwasawa_exists_proj
import Theorems.hex_9b.hex_ee.Thm_GlobalTheory_RealIwasawa_exists_diagonal_blocks
import Theorems.hex_e9.hex_58.Thm_GlobalTheory_RealIwasawa_exists_levi
import Theorems.hex_ff.hex_d3.Thm_GlobalTheory_RealIwasawa_inv_stable
import Theorems.hex_5e.hex_3c.Thm_GlobalTheory_RealIwasawa_proj_mul_eq
import Theorems.hex_f4.hex_41.Thm_GlobalTheory_RealIwasawa_proj_mulVec_eq_zero
import Theorems.hex_96.hex_48.Thm_GlobalTheory_RealIwasawa_exists_uMat
import Theorems.hex_ef.hex_5c.Thm_GlobalTheory_RealIwasawa_uMat_mul
import Theorems.hex_94.hex_5b.Thm_GlobalTheory_RealIwasawa_uMat_inv_mul
import Theorems.hex_40.hex_a5.Thm_GlobalTheory_RealIwasawa_uMat_mul_inv
import Theorems.hex_6e.hex_dc.Thm_GlobalTheory_RealIwasawa_uMat_form
import Theorems.hex_2d.hex_e9.Thm_GlobalTheory_RealIwasawa_proj_iso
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
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {n : ℕ}
variable {ε : Fin n → Bool}
variable {a : ℕ} {j : Fin a → ℕ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}
namespace GlobalTheory.RealIwasawa
theorem _root_.solution (hW : IsIsoFlag ε j W) (p : Formalism.REAL.UJ ε) (hp : ∀ i, ∀ y ∈ W i, uMat p *ᵥ y ∈ W i) :
    ∃ m ∈ flagM ε W, p * m⁻¹ ∈ flagN ε W := by
  let c : ℕ → Fin (a + 1) := fun i => ⟨min i a, by omega⟩
  have hc : Monotone c := fun i k h => Fin.mk_le_mk.2 (by omega)
  have hci : ∀ i : Fin (a + 1), c i = i := fun i => Fin.ext (by simp only [c]; omega)
  have hca : c a = Fin.last a := hci (Fin.last a)
  choose P hP0 hP1 hP2 using fun i => exists_proj (W i)
  have hr : ∀ i k, i ≤ k → P k * P i = P i := fun i k h => by
    simpa using proj_mul_eq (g := 1) (hP1 i) (hP2 k) (fun y hy => by simpa using hW.2.1 h hy)
  have hl : ∀ i k, i ≤ k → P i * P k = P i := fun i k h => by
    have := congrArg conjTranspose (hr i k h)
    rwa [conjTranspose_mul, hP0, hP0] at this
  have hq := fun i => inv_stable _ _ (uMat_inv_mul p) (W i) (hp i)
  obtain ⟨α, β, hβα, hα, hβ, hαT, hβT, hN⟩ := exists_diagonal_blocks (fun i => P (c i))
    (by
      refine Matrix.ext_iff_mulVec.2 fun y => ?_
      have := hP1 0 y
      rw [hW.1, Submodule.mem_bot] at this
      simpa [c] using this)
    (fun i k h => hl _ _ (hc h)) (fun i k h => hr _ _ (hc h)) (uMat p) (uMat p⁻¹) (uMat_inv_mul p)
    (fun i => proj_mul_eq (hP1 _) (hP2 _) (hp _)) (fun i => proj_mul_eq (hP1 _) (hP2 _) (hq _)) a
  replace hα : ∀ i, P i * α = α * P i := fun i => by simpa only [hci] using hα i
  replace hβ : ∀ i, P i * β = β * P i := fun i => by simpa only [hci] using hβ i
  rw [hca] at hβα hαT hβT
  obtain ⟨m, hm, hmT, hmT', hmβ, hmN⟩ := exists_levi (Formalism.REAL.Jm ε) (P (Fin.last a)) (uMat p) (uMat p⁻¹) α β
    (Formalism.REAL.Jm_conjTranspose ε) (Formalism.REAL.Jm_mul_self ε) (hP0 _) (hl _ _ le_rfl) (proj_iso hW (hP0 _) (hP1 _))
    (uMat_form p) (uMat_mul_inv p) (proj_mul_eq (hP1 _) (hP2 _) (hp _)) (proj_mul_eq (hP1 _) (hP2 _) (hq _)) hβα
    (by rw [hα, hαT]) hαT (by rw [hβ, hβT]) hβT
  simp only [star_eq_conjTranspose] at hm hmT' hmβ hmN
  obtain ⟨g, rfl, hg⟩ := exists_uMat m hm
  rw [← hg] at hmβ hmN
  have hu : ∀ y, uMat (p * g⁻¹) *ᵥ y - y = ((uMat p - uMat g) * uMat g⁻¹) *ᵥ y := fun y => by
    rw [sub_mul, uMat_mul_inv, Matrix.sub_mulVec, Matrix.one_mulVec, uMat_mul]
  have key : ∀ (x γ : Matrix (Fin n) (Fin n) ℂ), x * P (Fin.last a) = γ → ∀ i, x * P i = γ * P i := fun x γ h i => by
    rw [← h, mul_assoc, hr _ _ (Fin.le_last i)]
  refine ⟨g, fun i y hy => ⟨?_, ?_⟩, fun i y hy => ?_, fun y hy => ?_⟩
  · rw [← hP2 i y hy, Matrix.mulVec_mulVec, key _ _ hmT, ← hα, ← Matrix.mulVec_mulVec]
    exact hP1 _ _
  · have := congrArg conjTranspose (hα i)
    simp only [conjTranspose_mul, hP0] at this
    rw [← hP2 i y hy, Matrix.mulVec_mulVec, key _ _ hmT', this, ← Matrix.mulVec_mulVec]
    exact hP1 _ _
  · have h := hN i i.2
    have c1 : c i = i.castSucc := hci i.castSucc
    have c2 : c (i + 1) = i.succ := hci i.succ
    simp only [c1, c2] at h
    have e : (uMat p - uMat g) * P i.succ = (uMat p - α) * P i.succ := by rw [sub_mul, sub_mul, key _ _ hmT]
    rw [hu, ← hP2 _ y hy, Matrix.mulVec_mulVec, mul_assoc, key _ _ hmβ, ← hβ, ← mul_assoc, e, ← h, mul_assoc,
      ← Matrix.mulVec_mulVec]
    exact hP1 _ _
  · have hz := proj_mulVec_eq_zero (hP0 _) (hP1 _) hy
    have hy' : (1 - Formalism.REAL.Jm ε * P (Fin.last a) * Formalism.REAL.Jm ε) *ᵥ y = y := by
      simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hz]; simp
    rw [hu, ← hy', Matrix.mulVec_mulVec, ← hmN, ← Matrix.mulVec_mulVec]
    exact hP1 _ _
end GlobalTheory.RealIwasawa
