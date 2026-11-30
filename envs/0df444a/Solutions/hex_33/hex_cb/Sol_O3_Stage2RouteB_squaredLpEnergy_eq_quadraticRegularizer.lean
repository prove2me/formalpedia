-- Prove2me | solution 1 for O3.Stage2RouteB.squaredLpEnergy_eq_quadraticRegularizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:19:23.817963+00:00
-- url     : https://prove2.me/submissions/afac3a5b-62b5-48df-876f-62bce94cf34f

import Definitions.hex_56.hex_bd.Def_O3_Geometry
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_9c.hex_9f.Thm_O3_lpPower_nonneg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open scoped BigOperators
open O3 O3.Stage2RouteB
namespace O3.Stage2RouteB
theorem _root_.solution {p : ℝ} (_hp : 0 < p)
    {d : ℕ} (x : Point d) :
    squaredLpEnergy p x = quadraticRegularizer p 0 x := by
  simp only [squaredLpEnergy, quadraticRegularizer, sub_zero, lpNorm]
  congr 1
  calc
    lpPower p x ^ (2 / p) = lpPower p x ^ ((1 / p) * 2) := by
      congr 1
      ring
    _ = (lpPower p x ^ (1 / p)) ^ (2 : ℝ) :=
      Real.rpow_mul (lpPower_nonneg p x) _ _
    _ = (lpPower p x ^ (1 / p)) ^ (2 : ℕ) := by rw [Real.rpow_two]
end O3.Stage2RouteB
