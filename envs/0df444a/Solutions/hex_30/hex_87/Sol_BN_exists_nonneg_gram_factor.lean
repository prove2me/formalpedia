-- Prove2me | solution 1 for BN.exists_nonneg_gram_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:21:43.639332+00:00
-- url     : https://prove2.me/submissions/8b7f1da1-b558-439e-a111-8dc273044238

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_32.hex_9e.Thm_BN_euclid_nonneg
import Theorems.hex_16.hex_90.Thm_BN_normalize_inner
import Theorems.hex_dd.hex_76.Thm_BN_smul_normalize
import Theorems.hex_83.hex_c4.Thm_BN_det2_smul_right
import Theorems.hex_87.hex_fb.Thm_BN_det2_zero_right
import Theorems.hex_2c.hex_27.Thm_BN_rotateTo_zero
import Theorems.hex_ea.hex_7e.Thm_BN_rotateTo_apply_zero_vec
import Theorems.hex_a0.hex_06.Thm_BN_rotateTo_inner
import Theorems.hex_e9.hex_af.Thm_BN_rotateTo_eq_zero_iff
import Theorems.hex_9f.hex_d1.Thm_BN_det2_nonneg_of_min_snd
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
import Theorems.hex_ec.hex_be.Thm_BN_configExtendx_last
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_5c.hex_37.Thm_P2M_BN_configExtend__castSucc_089b21209123
import Theorems.hex_e6.hex_b4.Thm_P2M_BN_configExtend__last_25fc774a4db8
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.configExtendx_castSucc
attribute [local simp] BN.configExtendx_last
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxY_ne_idxZ
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero
attribute [local simp] P2M_BN_configExtend__castSucc_089b21209123
attribute [local simp] P2M_BN_configExtend__last_25fc774a4db8



set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (z : n → Fin 2 → ℝ)
    (hnn : ∀ i j, 0 ≤ z i ⬝ᵥ z j) :
    ∃ p q : n → ℝ, 0 ≤ p ∧ 0 ≤ q ∧
      gram z = vecMulVec p p + vecMulVec q q := by
  by_cases hz : ∀ i, z i = 0
  · refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    ext i j
    simp [gram, hz i, hz j]
  · push Not at hz
    obtain ⟨k, hk⟩ := hz
    set u := normalize (z k)
    have hu : u ⬝ᵥ u = 1 := normalize_inner hk
    set w : n → Fin 2 → ℝ := fun i => rotateTo u (z i)
    have hw_inner (i j : n) : w i ⬝ᵥ w j = z i ⬝ᵥ z j :=
      rotateTo_inner u (z i) (z j) hu
    have hw0 (i : n) : 0 ≤ w i 0 := by
      have : w i 0 = u ⬝ᵥ z i := rotateTo_zero u (z i)
      rw [this]
      change 0 ≤ u ⬝ᵥ z i
      simp only [u, normalize, smul_dotProduct, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (euclid_nonneg _)) (hnn k i)
    let s := Finset.univ.filter (fun i : n => z i ≠ 0)
    have hs : s.Nonempty := ⟨k, by simp [s, hk]⟩
    obtain ⟨imin, himem, hmin⟩ :=
      s.exists_min_image (fun i => normalize (w i) 1) hs
    have hzmin : z imin ≠ 0 := by
      simpa [s, Finset.mem_filter] using himem
    have hwmin : w imin ≠ 0 :=
      mt (rotateTo_eq_zero_iff u (z imin) hu).mp hzmin
    set α := normalize (w imin)
    have hα : α ⬝ᵥ α = 1 := normalize_inner hwmin
    have hα0 : 0 ≤ α 0 := by
      simp [α, normalize, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (euclid_nonneg _)) (hw0 imin)
    refine ⟨fun i => α ⬝ᵥ w i, fun i => det2 α (w i), ?_, ?_, ?_⟩
    · intro i
      change 0 ≤ α ⬝ᵥ w i
      simp only [α, normalize, smul_dotProduct, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (euclid_nonneg _)) (by
        rw [hw_inner]
        exact hnn imin i)
    · intro i
      change 0 ≤ det2 α (w i)
      by_cases hzi : z i = 0
      · simp [w, hzi, rotateTo_apply_zero_vec, det2_zero_right]
      · have hwi : w i ≠ 0 := mt (rotateTo_eq_zero_iff u (z i) hu).mp hzi
        have hγ : normalize (w i) ⬝ᵥ normalize (w i) = 1 := normalize_inner hwi
        have hγ0 : 0 ≤ normalize (w i) 0 := by
          simp [normalize, Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr (euclid_nonneg _)) (hw0 i)
        have hord : α 1 ≤ normalize (w i) 1 :=
          hmin i (by simp [s, hzi])
        have hdet : 0 ≤ det2 α (normalize (w i)) :=
          det2_nonneg_of_min_snd hα hγ hα0 hγ0 hord
        have : det2 α (w i) = euclid (w i) * det2 α (normalize (w i)) := by
          calc
            det2 α (w i) = det2 α (euclid (w i) • normalize (w i)) := by
              rw [smul_normalize hwi]
            _ = euclid (w i) * det2 α (normalize (w i)) := det2_smul_right _ _ _
        rw [this]
        exact mul_nonneg (euclid_nonneg _) hdet
    · ext i j
      calc
        gram z i j = z i ⬝ᵥ z j := rfl
        _ = w i ⬝ᵥ w j := (hw_inner i j).symm
        _ = rotateTo α (w i) ⬝ᵥ rotateTo α (w j) :=
          (rotateTo_inner α (w i) (w j) hα).symm
        _ = (α ⬝ᵥ w i) * (α ⬝ᵥ w j) + det2 α (w i) * det2 α (w j) := by
          simp [rotateTo, dotProduct, Fin.sum_univ_two]
        _ = (vecMulVec (fun i => α ⬝ᵥ w i) (fun i => α ⬝ᵥ w i) +
              vecMulVec (fun i => det2 α (w i)) (fun i => det2 α (w i))) i j := by
          simp [vecMulVec_apply]
end BN
