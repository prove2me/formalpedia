-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_solve_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:15:40.400133+00:00
-- url     : https://prove2.me/submissions/bb7ddfee-ad50-4015-bb4e-daed44b3a651

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Theorems.hex_a3.hex_66.Thm_GroundTheory_PAdicHodge_TeichLift_zpow_pow_comm
import Theorems.hex_17.hex_63.Thm_GroundTheory_PAdicHodge_TeichLift_max_pow_le
import Theorems.hex_1a.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_add
import Theorems.hex_0b.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_neg
import Theorems.hex_65.hex_95.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_twistFrob_le
import Theorems.hex_d0.hex_a0.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_res_untwist
import Theorems.hex_77.hex_02.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_untwist_pow_le
import Theorems.hex_41.hex_f7.Thm_GroundTheory_PAdicHodge_TeichLift_mul_pow_mul_pow_pred_le
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_64.hex_b5.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_bigPart_eq_zero_or
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_61.hex_44.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ofAll
import Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res
import Theorems.hex_99.hex_e4.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_pow_le
import Theorems.hex_55.hex_8c.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeffB_bigPart_le
import Theorems.hex_1d.hex_28.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeffB_smallPart_le
import Theorems.hex_be.hex_51.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeffB_smallPart_lt
import Theorems.hex_c3.hex_7f.Thm_GroundTheory_PAdicHodge_TeichLift_ofAll_add
import Theorems.hex_7e.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ofAll_congr
import Theorems.hex_8e.hex_ce.Thm_GroundTheory_PAdicHodge_TeichLift_res_ofAll
import Theorems.hex_fd.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_res_res
import Theorems.hex_e7.hex_16.Thm_GroundTheory_PAdicHodge_TeichLift_smallPart_add_bigPart
import Theorems.hex_e1.hex_71.Thm_GroundTheory_PAdicHodge_convergesAt_of_norm_le
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
variable {F}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1}
    (A A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (hAA : A * A' = 1) (N : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hAσ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A i j) ≤ C)
    (hA'σ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A' i j) ≤ C)
    (hA'σ2 : ∀ i j, T.extNorm ρ (F.radPow2 ρ) (A' i j) ≤ C)
    (hN : 8 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) ≤ 1)
    (y : Fin n → T.B) (hy : ∀ i, T.ConvAll (y i)) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : ∀ i, gaussNorm (T.coeffB (y i)) (F.powRadius ρ) ≤ Y) :
    ∃ z : Fin n → T.RobbaExt ρ,
      (∀ i, T.extNorm (F.powRadius ρ) (topRad _) (F.twistFrob A N ρ (F.powRadius_le_self ρ) z i -
        T.res (F.powRadius_le_self ρ) (z i) - T.ofAll (y i) (hy i) (F.powRadius ρ)) ≤ Y / 2) ∧
      (∀ i, T.extNorm ρ (F.radPow ρ) (z i) ≤ Y) ∧
      (∀ i, T.extNorm ρ (topRad ρ) (z i) ^ p ^ F.a ≤ C * Y) := by
  have hq2 : 2 ≤ p ^ F.a := F.two_le_q ha
  have hq0 : p ^ F.a ≠ 0 := by omega
  have hρ0 : (0 : ℝ) < ρ := ρ.2.1
  have hρ1 : (ρ : ℝ) < 1 := ρ.2.2
  have hσ0 : (0 : ℝ) < F.powRadius ρ := (F.powRadius ρ).2.1
  have hσ1 : (F.powRadius ρ : ℝ) < 1 := (F.powRadius ρ).2.2
  have hσρ : (F.powRadius ρ : ℝ) ≤ ρ := F.powRadius_le_self ρ
  have hρr : (ρ : ℝ) ≤ F.rootRadius ρ := F.le_rootRadius ρ
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hκ0 : 0 < (F.powRadius ρ : ℝ) ^ N := pow_pos hσ0 N
  have hκ1 : (F.powRadius ρ : ℝ) ^ N ≤ 1 := pow_le_one₀ hσ0.le hσ1.le
  have hlam0 : 0 ≤ (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) := pow_nonneg hσ0.le _

  set θ : ℝ := ((F.powRadius ρ : ℝ) ^ N / (2 * C)) ^ (((p ^ F.a - 1 : ℕ) : ℝ)⁻¹) with hθdef
  have h2C : 0 < 2 * C := mul_pos two_pos hC0
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (div_pos hκ0 h2C) _
  have hθq : θ ^ (p ^ F.a - 1) = (F.powRadius ρ : ℝ) ^ N / (2 * C) :=
    Real.rpow_inv_natCast_pow (div_pos hκ0 h2C).le (by omega)
  have hθC : θ ^ (p ^ F.a - 1) ≤ C := by
    rw [hθq, div_le_iff₀ h2C]; nlinarith

  set ys : Fin n → T.B := fun i => T.smallPart θ (y i) with hysdef
  set yb : Fin n → T.B := fun i => T.bigPart θ (y i) with hybdef
  have hys : ∀ i, T.ConvAll (ys i) := fun i r h0 h1 =>
    (convergesAt_of_norm_le h0 (T.norm_coeffB_smallPart_le hθ0 _) (hy i r h0 h1)).1
  have hyb : ∀ i, T.ConvAll (yb i) := fun i r h0 h1 =>
    (convergesAt_of_norm_le h0 (T.norm_coeffB_bigPart_le θ _) (hy i r h0 h1)).1
  have hysσ : ∀ i, gaussNorm (T.coeffB (ys i)) (F.powRadius ρ) ≤ Y := fun i =>
    (convergesAt_of_norm_le hσ0 (T.norm_coeffB_smallPart_le hθ0 _) (hy i _ hσ0 hσ1)).2.trans (hY i)
  have hybσ : ∀ i, gaussNorm (T.coeffB (yb i)) (F.powRadius ρ) ≤ Y := fun i =>
    (convergesAt_of_norm_le hσ0 (T.norm_coeffB_bigPart_le θ _) (hy i _ hσ0 hσ1)).2.trans (hY i)

  have hS1 : ∀ i, T.extNorm ρ (topRad ρ) (T.ofAll (ys i) (hys i) ρ) ^ p ^ F.a ≤
      θ ^ (p ^ F.a - 1) * Y := fun i => by
    rw [extNorm_ofAll]
    refine (T.gaussNorm_pow_le hθ0.le (fun k => (T.norm_coeffB_smallPart_lt hθ0 _ k).le)
      (by omega) hρ0 hρ1).trans (mul_le_mul_of_nonneg_left (hysσ i) (by positivity))

  have hB1 : ∀ i, gaussNorm (T.coeffB (yb i)) ((F.powRadius (F.powRadius ρ) : ℝ)) ≤
      Y ^ p ^ F.a / θ ^ (p ^ F.a - 1) := fun i => gaussNorm_le fun k => by
    rcases T.coeffB_bigPart_eq_zero_or θ (y i) k with h | h
    · rw [h, norm_zero, zero_mul]; exact div_nonneg (pow_nonneg hY0 _) (pow_nonneg hθ0.le _)
    · have hw : ‖T.coeffB (yb i) k‖ * (F.powRadius ρ : ℝ) ^ k ≤ Y :=
        (mul_le_mul_of_nonneg_right (T.norm_coeffB_bigPart_le θ _ k) (zpow_pos hσ0 k).le).trans
          (((hy i _ hσ0 hσ1).le_gaussNorm k).trans (hY i))
      rw [le_div_iff₀ (pow_pos hθ0 _)]
      show ‖T.coeffB (yb i) k‖ * ((F.powRadius ρ : ℝ) ^ p ^ F.a) ^ k * θ ^ (p ^ F.a - 1) ≤ _
      rw [← zpow_pow_comm]
      exact (mul_pow_mul_pow_pred_le (by omega) hθ0.le h (zpow_pos hσ0 k).le).trans
        (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (zpow_pos hσ0 k).le) hw _)

  set w : Fin n → T.RobbaExt ρ := fun j => T.ofAll (yb j) (hyb j) ρ with hwdef
  set z : Fin n → T.RobbaExt ρ := fun i => -T.ofAll (ys i) (hys i) ρ +
    T.res hρr (F.untwist A' N w i) with hzdef

  let sσ : Set.Ioc (0 : ℝ) (F.rootRadius ρ) := ⟨F.powRadius ρ, hσ0, hσρ.trans hρr⟩
  let sρ : Set.Ioc (0 : ℝ) (F.rootRadius ρ) := ⟨ρ, hρ0, hρr⟩
  have hBσ : ∀ i, T.extNorm (F.rootRadius ρ) sσ (F.untwist A' N w i) ≤ Y / 2 := fun i => by
    have h1 := extNorm_untwist_pow_le N A' w sσ hC0.le
      (div_nonneg (pow_nonneg hY0 _) (pow_nonneg hθ0.le _)) (fun i j => hA'σ2 i j)
      (fun j => by rw [extNorm_ofAll]; exact hB1 j) i
    have hlam : ((F.powRadius ρ : ℝ) ^ p ^ F.a) ^ N =
        (F.powRadius ρ : ℝ) ^ N * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1
      rw [Nat.mul_sub_one, Nat.add_sub_cancel' (Nat.le_mul_of_pos_right N (by omega)), mul_comm]
    have h2 : ((F.powRadius ρ : ℝ) ^ p ^ F.a) ^ N * (C * (Y ^ p ^ F.a / θ ^ (p ^ F.a - 1))) ≤
        (Y / 2) ^ p ^ F.a := by
      rw [hlam, hθq, div_pow]
      have h8 : 2 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) ≤ 1 := by
        have : 0 ≤ 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) := by positivity
        nlinarith
      rw [le_div_iff₀ (by positivity)]
      have e : (F.powRadius ρ : ℝ) ^ N * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) *
          (C * (Y ^ p ^ F.a / ((F.powRadius ρ : ℝ) ^ N / (2 * C)))) * 2 ^ p ^ F.a =
          (2 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1))) * Y ^ p ^ F.a := by
        field_simp
      rw [e]
      exact (mul_le_mul_of_nonneg_right h8 (pow_nonneg hY0 _)).trans (one_mul _).le
    exact (pow_le_pow_iff_left₀ (T.extNorm_nonneg _ _) (by linarith) hq0).1 (h1.trans h2)
  have hBρ : ∀ i, T.extNorm (F.rootRadius ρ) sρ (F.untwist A' N w i) ^ p ^ F.a ≤ C * Y := fun i => by
    have h1 := extNorm_untwist_pow_le N A' w sρ hC0.le hY0 (fun i j => hA'σ i j)
      (fun j => by rw [extNorm_ofAll]; exact hybσ j) i
    refine h1.trans ?_
    calc ((ρ : ℝ) ^ p ^ F.a) ^ N * (C * Y) ≤ 1 * (C * Y) :=
          mul_le_mul_of_nonneg_right hκ1 (mul_nonneg hC0.le hY0)
      _ = C * Y := one_mul _
  refine ⟨z, fun i => ?_, fun i => ?_, fun i => ?_⟩
  ·
    have hz : z = -(fun j => T.ofAll (ys j) (hys j) ρ) +
        (fun j => T.res hρr (F.untwist A' N w j)) := by
      funext j; simp only [hzdef, Pi.add_apply, Pi.neg_apply]
    have e3 : F.twistFrob A N ρ (F.powRadius_le_self ρ) z i =
        -F.twistFrob A N ρ (F.powRadius_le_self ρ) (fun j => T.ofAll (ys j) (hys j) ρ) i +
          T.ofAll (yb i) (hyb i) (F.powRadius ρ) := by
      rw [hz, twistFrob_add, twistFrob_neg, twistFrob_res_untwist A N A' hAA]
      simp only [Pi.add_apply, Pi.neg_apply, hwdef, res_ofAll]
    have e1 : T.res (F.powRadius_le_self ρ) (z i) = -T.ofAll (ys i) (hys i) (F.powRadius ρ) +
        T.res (hσρ.trans hρr) (F.untwist A' N w i) := by
      simp only [hzdef, map_add, map_neg, res_ofAll, res_res]
    have e2 : T.ofAll (y i) (hy i) (F.powRadius ρ) = T.ofAll (ys i) (hys i) (F.powRadius ρ) +
        T.ofAll (yb i) (hyb i) (F.powRadius ρ) := by
      rw [← ofAll_add]; exact ofAll_congr _ _ (T.smallPart_add_bigPart θ (y i)).symm _
    rw [e3, e1, e2]
    have e : -F.twistFrob A N ρ (F.powRadius_le_self ρ) (fun j => T.ofAll (ys j) (hys j) ρ) i +
        T.ofAll (yb i) (hyb i) (F.powRadius ρ) - (-T.ofAll (ys i) (hys i) (F.powRadius ρ) +
          T.res (hσρ.trans hρr) (F.untwist A' N w i)) -
        (T.ofAll (ys i) (hys i) (F.powRadius ρ) + T.ofAll (yb i) (hyb i) (F.powRadius ρ)) =
        -F.twistFrob A N ρ (F.powRadius_le_self ρ) (fun j => T.ofAll (ys j) (hys j) ρ) i +
          -T.res (hσρ.trans hρr) (F.untwist A' N w i) := by ring
    rw [e]
    refine (T.extNorm_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [extNorm_neg]
      have h1 := extNorm_twistFrob_le A N (F.powRadius_le_self ρ) (fun j => T.ofAll (ys j) (hys j) ρ)
        (topRad ρ) hC0.le (by positivity) (fun i j => hAσ i j) hS1 i
      refine h1.trans (le_of_eq ?_)
      show (((ρ : ℝ) ^ p ^ F.a) ^ N)⁻¹ * (C * (θ ^ (p ^ F.a - 1) * Y)) = Y / 2
      rw [hθq]
      field_simp
      rfl
    · rw [extNorm_neg, extNorm_res]; exact hBσ i
  ·
    simp only [hzdef]
    refine (T.extNorm_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [extNorm_neg, extNorm_ofAll]; exact hysσ i
    · rw [extNorm_res]; exact (hBσ i).trans (by linarith)
  ·
    simp only [hzdef]
    refine (pow_le_pow_left₀ (T.extNorm_nonneg _ _) (T.extNorm_add_le _ _ _) _).trans
      (max_pow_le (T.extNorm_nonneg _ _) (T.extNorm_nonneg _ _) ?_ ?_)
    · rw [extNorm_neg]
      exact (hS1 i).trans (mul_le_mul_of_nonneg_right hθC hY0)
    · rw [extNorm_res]; exact hBρ i
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
