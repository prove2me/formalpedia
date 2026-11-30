-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.minimizer_kernel_gradient_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:17.483737+00:00
-- url     : https://prove2.me/submissions/b8ad9298-9e79-4c42-a0f5-455b8320e186

import Definitions.hex_7c.hex_9c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeSupport
import Definitions.hex_1a.hex_1c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ConditionalSmoothness
import Theorems.hex_11.hex_d4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_minimizer_kernel_gradient_lipschitz
import Theorems.hex_42.hex_9c.Thm_O3_lpNorm_eq_zero_iff
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
attribute [local simp] O3.lpNorm_zero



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
    {x vx vy : Point d}
    (hvx : IsInfimalMinimizer kernel chi ell x vx)
    (hvy : IsInfimalMinimizer kernel chi ell x vy)
    (hux : lpNorm p ((1 / chi) • vx) ≤ 1)
    (huy : lpNorm p ((1 / chi) • vy) ≤ 1) :
    kernel.gradPhi ((1 / chi) • vx) =
      kernel.gradPhi ((1 / chi) • vy) := by
  have h := minimizer_kernel_gradient_lipschitz kernel hp hchi hM ell hconv
    hgradPhi hcoco hvx hvy hux huy
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hzeroP : lpNorm p (x - x) = 0 := by
    change O3.lpNorm p (x - x) = 0
    rw [sub_self, O3.lpNorm_zero hp0]
  rw [hzeroP, mul_zero] at h
  have hz : lpNorm (conjugateExponent p)
      (kernel.gradPhi ((1 / chi) • vx) -
        kernel.gradPhi ((1 / chi) • vy)) = 0 :=
    le_antisymm h (O3.lpNorm_nonneg _ _)
  exact sub_eq_zero.mp ((O3.lpNorm_eq_zero_iff
    (lt_trans zero_lt_one (O3.one_lt_conjugateExponent hp))).mp hz)
end V7.Stage5AboveTwoLowerS5A2Envelope
