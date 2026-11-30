-- Prove2me | solution 1 for O3.Stage3Anchor.smoothPathRemainderDeriv_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:26.626252+00:00
-- url     : https://prove2.me/submissions/e2fe2c41-a3a8-4310-a9b1-12a3bd2388b5

import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_84.hex_1e.Thm_O3_pairing_le_lpNorm_mul
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
open O3.Stage3Anchor
namespace O3.Stage3Anchor
theorem _root_.solution {d : ℕ} {p q L t : ℝ}
    {grad : Vec d → Vec d}
    (hp : 1 < p) (hpq : p.HolderConjugate q)
    (hsmooth : IsLpSmooth p q L grad) (x y : Vec d)
    (ht0 : 0 ≤ t) :
    smoothPathRemainderDeriv p L grad x y t ≤ 0 := by
  let h := y - x
  let z := AffineMap.lineMap x y t
  have hzsub : z - x = t • h := by
    funext i
    simp only [z, h, AffineMap.lineMap_apply_module', Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hnorm : lpNorm p (z - x) = t * lpNorm p h := by
    rw [hzsub, Stage2RouteC.lpNorm_smul (by linarith : 1 ≤ p), abs_of_nonneg ht0]
  have hholder := pairing_le_lpNorm_mul hpq.symm (grad z - grad x) h
  have hlip := hsmooth z x
  rw [hnorm] at hlip
  have hnormh : 0 ≤ lpNorm p h := lpNorm_nonneg p h
  have hmul := mul_le_mul_of_nonneg_right hlip hnormh
  have hpairEq :
      pairing (grad z) h - pairing (grad x) h = pairing (grad z - grad x) h := by
    simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  change pairing (grad z) h - pairing (grad x) h -
      L * t * (lpNorm p h) ^ (2 : ℕ) ≤ 0
  rw [hpairEq]
  nlinarith
end O3.Stage3Anchor
