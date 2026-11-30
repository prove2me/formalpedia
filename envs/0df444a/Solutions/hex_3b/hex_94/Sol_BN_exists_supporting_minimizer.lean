-- Prove2me | solution 1 for BN.exists_supporting_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:45:19.660569+00:00
-- url     : https://prove2.me/submissions/00033733-232a-4f0e-b243-b2d66145a6a2

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_32.hex_9e.Thm_BN_euclid_nonneg
import Theorems.hex_25.hex_55.Thm_BN_euclid_pos
import Theorems.hex_16.hex_90.Thm_BN_normalize_inner
import Theorems.hex_dd.hex_76.Thm_BN_smul_normalize
import Theorems.hex_83.hex_c4.Thm_BN_det2_smul_right
import Theorems.hex_2c.hex_27.Thm_BN_rotateTo_zero
import Theorems.hex_e9.hex_af.Thm_BN_rotateTo_eq_zero_iff
import Theorems.hex_9f.hex_d1.Thm_BN_det2_nonneg_of_min_snd
import Theorems.hex_9c.hex_cd.Thm_BN_det2_rotateTo
import Theorems.hex_81.hex_84.Thm_BN_normalize_rotateTo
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
set_option maxHeartbeats 400000
namespace BN
theorem _root_.solution [Nonempty n] (z : n → Fin 2 → ℝ)
    (hnz : ∀ i, z i ≠ 0) {w : Fin 2 → ℝ} (hw : w ≠ 0)
    (hwz : ∀ i, 0 < w ⬝ᵥ z i) :
    ∃ i0 : n, ∀ i, 0 ≤ det2 (normalize (z i0)) (z i) := by
  set u := normalize w
  have hu : u ⬝ᵥ u = 1 := normalize_inner hw
  let wr : n → Fin 2 → ℝ := fun i => rotateTo u (z i)
  have hwr0 (i : n) : 0 < wr i 0 := by
    simp only [wr, rotateTo_zero, u, normalize, smul_dotProduct, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (euclid_pos hw)) (hwz i)
  have hwrnz (i : n) : wr i ≠ 0 :=
    mt (rotateTo_eq_zero_iff u (z i) hu).mp (hnz i)
  obtain ⟨i0, _, hmin⟩ :=
    Finset.univ.exists_min_image (fun i : n => normalize (wr i) 1) Finset.univ_nonempty
  refine ⟨i0, fun i => ?_⟩
  have hα : normalize (wr i0) ⬝ᵥ normalize (wr i0) = 1 :=
    normalize_inner (hwrnz i0)
  have hγ : normalize (wr i) ⬝ᵥ normalize (wr i) = 1 :=
    normalize_inner (hwrnz i)
  have hα0 : 0 ≤ normalize (wr i0) 0 := by
    simp [normalize, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (euclid_nonneg _)) (hwr0 i0).le
  have hγ0 : 0 ≤ normalize (wr i) 0 := by
    simp [normalize, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (euclid_nonneg _)) (hwr0 i).le
  have hdet : 0 ≤ det2 (normalize (wr i0)) (normalize (wr i)) :=
    det2_nonneg_of_min_snd hα hγ hα0 hγ0 (hmin i (Finset.mem_univ i))
  have hswap : det2 (normalize (z i0)) (z i) =
      euclid (wr i) * det2 (normalize (wr i0)) (normalize (wr i)) := by
    calc
      det2 (normalize (z i0)) (z i)
          = det2 (rotateTo u (normalize (z i0))) (rotateTo u (z i)) :=
            (det2_rotateTo u _ _ hu).symm
      _ = det2 (normalize (rotateTo u (z i0))) (wr i) := by
            rw [← normalize_rotateTo u (z i0) hu (hnz i0)]
      _ = det2 (normalize (wr i0)) (euclid (wr i) • normalize (wr i)) := by
            rw [smul_normalize (hwrnz i)]
      _ = euclid (wr i) * det2 (normalize (wr i0)) (normalize (wr i)) :=
            det2_smul_right _ _ _
  rw [hswap]
  exact mul_nonneg (euclid_nonneg _) hdet
end BN
