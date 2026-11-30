-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.minimizer_kernel_gradient_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:49:58.591948+00:00
-- url     : https://prove2.me/submissions/30d6028a-21ee-43e7-8e73-5cc5c5a3439e

import Definitions.hex_7c.hex_9c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeSupport
import Definitions.hex_1a.hex_1c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ConditionalSmoothness
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_84.hex_1e.Thm_O3_pairing_le_lpNorm_mul
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_01.hex_10.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_minimizer_supporting_inequality
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply


section
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
private lemma minimizer_monotonicity_core
    (kernel : SmoothingKernelData p d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hgradPhi : O3.IsCoordinateGradient kernel.phi kernel.gradPhi)
    {x y vx vy : Point d}
    (hvx : IsInfimalMinimizer kernel chi ell x vx)
    (hvy : IsInfimalMinimizer kernel chi ell y vy) :
    chi * O3.pairing
        (kernel.gradPhi ((1 / chi) • vx) -
          kernel.gradPhi ((1 / chi) • vy))
        (((1 / chi) • vx) - ((1 / chi) • vy)) ≤
      O3.pairing
        (kernel.gradPhi ((1 / chi) • vx) -
          kernel.gradPhi ((1 / chi) • vy)) (y - x) := by
  let ux : Point d := (1 / chi) • vx
  let uy : Point d := (1 / chi) • vy
  let D : Point d := kernel.gradPhi ux - kernel.gradPhi uy
  have hx := minimizer_supporting_inequality kernel hchi ell hconv hgradPhi hvx
    (y + vy)
  have hy := minimizer_supporting_inequality kernel hchi ell hconv hgradPhi hvy
    (x + vx)
  have hscaleX : vx = chi • ux := by
    dsimp [ux]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hchi.ne']
  have hscaleY : vy = chi • uy := by
    dsimp [uy]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hchi.ne']
  have hdiff : y + vy - (x + vx) = (y - x) - chi • (ux - uy) := by
    rw [hscaleX, hscaleY]
    module
  change ell (x + vx) + O3.pairing (-kernel.gradPhi ux)
      (y + vy - (x + vx)) ≤ ell (y + vy) at hx
  change ell (y + vy) + O3.pairing (-kernel.gradPhi uy)
      (x + vx - (y + vy)) ≤ ell (x + vx) at hy
  have hsum : O3.pairing (-kernel.gradPhi ux)
        (y + vy - (x + vx)) +
      O3.pairing (-kernel.gradPhi uy)
        (x + vx - (y + vy)) ≤ 0 := by linarith
  have hpair : O3.pairing (-kernel.gradPhi ux)
        (y + vy - (x + vx)) +
      O3.pairing (-kernel.gradPhi uy)
        (x + vx - (y + vy)) =
      -O3.pairing D (y + vy - (x + vx)) := by
    have hrev : x + vx - (y + vy) = -(y + vy - (x + vx)) := by module
    rw [hrev]
    dsimp [D]
    simp only [O3.pairing, Pi.neg_apply, Pi.sub_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hpair, hdiff] at hsum
  have hexpand : -O3.pairing D ((y - x) - chi • (ux - uy)) =
      -O3.pairing D (y - x) + chi * O3.pairing D (ux - uy) := by
    simp only [O3.pairing, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hexpand] at hsum
  dsimp [D, ux, uy] at hsum ⊢
  linarith
end V7.Stage5AboveTwoLowerS5A2Envelope
end

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (kernel : SmoothingKernelData p d) {chi M : ℝ}
    (hp : 1 < p) (hchi : 0 < chi) (hM : 0 ≤ M)
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hgradPhi : O3.IsCoordinateGradient kernel.phi kernel.gradPhi)
    (hcoco : KernelCocoerciveOnUnit p M kernel.gradPhi)
    {x y vx vy : Point d}
    (hvx : IsInfimalMinimizer kernel chi ell x vx)
    (hvy : IsInfimalMinimizer kernel chi ell y vy)
    (hux : lpNorm p ((1 / chi) • vx) ≤ 1)
    (huy : lpNorm p ((1 / chi) • vy) ≤ 1) :
    lpNorm (conjugateExponent p)
        (kernel.gradPhi ((1 / chi) • vx) -
          kernel.gradPhi ((1 / chi) • vy)) ≤
      (M / chi) * lpNorm p (x - y) := by
  let D : Point d := kernel.gradPhi ((1 / chi) • vx) -
    kernel.gradPhi ((1 / chi) • vy)
  let G : ℝ := lpNorm (conjugateExponent p) D
  have hG : 0 ≤ G := O3.lpNorm_nonneg _ _
  by_cases hG0 : G = 0
  · rw [show lpNorm (conjugateExponent p)
        (kernel.gradPhi ((1 / chi) • vx) -
          kernel.gradPhi ((1 / chi) • vy)) = 0 by simpa [G, D] using hG0]
    exact mul_nonneg (div_nonneg hM hchi.le) (O3.lpNorm_nonneg p _)
  · have hGpos : 0 < G := lt_of_le_of_ne hG (Ne.symm hG0)
    have hmono := minimizer_monotonicity_core kernel hchi ell hconv hgradPhi
      hvx hvy
    have hc := hcoco ((1 / chi) • vx) ((1 / chi) • vy) hux huy
    have hholder := O3.pairing_le_lpNorm_mul
      (O3.holderConjugate_conjugateExponent hp).symm D (y - x)
    have hnormSymm : lpNorm p (y - x) = lpNorm p (x - y) := by
      rw [show y - x = -(x - y) by module]
      change O3.lpNorm p (-(x - y)) = O3.lpNorm p (x - y)
      simpa using O3.Stage2RouteC.lpNorm_smul hp.le (-1 : ℝ) (x - y)
    change chi * O3.pairing D
      (((1 / chi) • vx) - ((1 / chi) • vy)) ≤
        O3.pairing D (y - x) at hmono
    change G ^ (2 : ℕ) ≤ M * O3.pairing D
      (((1 / chi) • vx) - ((1 / chi) • vy)) at hc
    change O3.pairing D (y - x) ≤ G * lpNorm p (y - x) at hholder
    rw [hnormSymm] at hholder
    change G ≤ (M / chi) * lpNorm p (x - y)
    have hcore : chi * G ^ (2 : ℕ) ≤
        M * G * lpNorm p (x - y) := by
      nlinarith [mul_le_mul_of_nonneg_left hmono hM]
    rw [show G ^ (2 : ℕ) = G * G by ring] at hcore
    have hcore' : G * (chi * G) ≤
        G * (M * lpNorm p (x - y)) := by
      nlinarith
    have hcancel := le_of_mul_le_mul_left hcore' hGpos
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hchi).2
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using hcancel)
end V7.Stage5AboveTwoLowerS5A2Envelope
