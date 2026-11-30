-- Prove2me | solution 1 for BN.exists_config_of_unique_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:45:01.393248+00:00
-- url     : https://prove2.me/submissions/c2218a85-88f0-41dd-9f20-840fa02fb2aa

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_25.hex_55.Thm_BN_euclid_pos
import Theorems.hex_16.hex_90.Thm_BN_normalize_inner
import Theorems.hex_a0.hex_06.Thm_BN_rotateTo_inner
import Theorems.hex_2f.hex_c3.Thm_BN_smul_rotateTo_normalize_self
import Theorems.hex_96.hex_c6.Thm_BN_exists_config_of_rotated_unique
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
theorem _root_.solution (z : n → Fin 2 → ℝ)
    (hnz : ∀ i, z i ≠ 0)
    (hopen : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ ∀ i, 0 < w ⬝ᵥ z i)
    (hneg : ∃ i j, z i ⬝ᵥ z j < 0) (i0 : n)
    (hside : ∀ i, 0 ≤ det2 (normalize (z i0)) (z i))
    (huniq : ∀ i, det2 (normalize (z i0)) (z i) = 0 → i = i0) :
    ∃ (k p : ℕ) (_ : 0 < k) (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
      (e : n ≃ ConfigIdx k p) (c : ℝ),
      0 < c ∧ (∀ i, 0 < s i) ∧ (∀ i, 0 < t i) ∧ (∀ j, 0 < ρ j) ∧ (∀ j, 0 ≤ x j) ∧
        ∀ i, c • rotateTo (normalize (z i0)) (z i) = configVec s t ρ x (e i) := by
  obtain ⟨w, hw0, hw⟩ := hopen
  have := hw i0
  set u := normalize (z i0)
  set c := (euclid (z i0))⁻¹
  have hc : 0 < c := inv_pos.mpr (euclid_pos (hnz i0))
  have hu : u ⬝ᵥ u = 1 := normalize_inner (hnz i0)
  let z' : n → Fin 2 → ℝ := fun i => c • rotateTo u (z i)
  have hz0' : z' i0 = z0 := smul_rotateTo_normalize_self (hnz i0)
  have hup' : ∀ i, i ≠ i0 → 0 < z' i 1 := by
    intro i hi
    have hdet : 0 < det2 u (z i) :=
      lt_of_le_of_ne (hside i) fun h => hi (huniq i h.symm)
    simpa [z', u, c, rotateTo, smul_eq_mul] using mul_pos hc hdet
  have h1 : ∀ i, 0 ≤ z' i 1 := by
    intro i
    rcases eq_or_ne i i0 with rfl | hi
    · simp [hz0']
    · exact (hup' i hi).le
  have hleft' : ∃ i, z' i 0 < 0 := by
    obtain ⟨a, b, hab⟩ := hneg
    have hgram : z' a ⬝ᵥ z' b = c ^ 2 * (z a ⬝ᵥ z b) := by
      simp only [z', smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [rotateTo_inner u (z a) (z b) hu]
      ring
    have hneg' : z' a ⬝ᵥ z' b < 0 := by
      rw [hgram]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hc) hab
    by_contra hall
    push Not at hall
    have hnn : 0 ≤ z' a ⬝ᵥ z' b := by
      simp [dotProduct, Fin.sum_univ_two]
      nlinarith [hall a, hall b, h1 a, h1 b]
    exact not_le.mpr hneg' hnn
  obtain ⟨k, p, hk, s, t, ρ, x, e, hs, ht, hρ, hx, hz'⟩ :=
    exists_config_of_rotated_unique z' i0 hz0' hup' hleft'
  exact ⟨k, p, hk, s, t, ρ, x, e, c, hc, hs, ht, hρ, hx, hz'⟩
end BN
