-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AFinalRepair.lpNorm_powerDualityMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:46:55.203145+00:00
-- url     : https://prove2.me/submissions/64d56df4-546e-403e-a8a6-9532064a7d4f

import Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Mathlib.Analysis.InnerProductSpace.NormPow
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Theorems.hex_db.hex_50.Thm_O3_Stage2RouteB_abs_powerDuality_coordinate
import Theorems.hex_b6.hex_05.Thm_O3_Stage2RouteB_mul_conjugateExponent_sub_one
import Theorems.hex_a7.hex_90.Thm_O3_conjugateExponent_eq
import Theorems.hex_9c.hex_9f.Thm_O3_lpPower_nonneg


set_option autoImplicit true
open scoped BigOperators
open Asymptotics
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AFinalRepair
open S5ARepair
namespace V7.Stage5AboveTwoLower.S5AFinalRepair
theorem _root_.solution {r : ℝ} (hr : 1 < r) {d : ℕ} (x : Point d) :
    O3.lpNorm (O3.conjugateExponent r) (O3.powerDualityMap r x) =
      O3.lpNorm r x ^ (r - 1) := by
  have hpower : O3.lpPower (O3.conjugateExponent r) (O3.powerDualityMap r x) =
      O3.lpPower r x := by
    unfold O3.lpPower O3.powerDualityMap
    apply Finset.sum_congr rfl
    intro i _
    rw [O3.Stage2RouteB.abs_powerDuality_coordinate hr]
    rw [← Real.rpow_mul (abs_nonneg (x i))]
    rw [O3.Stage2RouteB.mul_conjugateExponent_sub_one hr]
  unfold O3.lpNorm
  rw [hpower]
  have hbase : 0 ≤ O3.lpPower r x := O3.lpPower_nonneg r x
  have hr0 : r ≠ 0 := by linarith
  have hr10 : r - 1 ≠ 0 := by linarith
  rw [show 1 / O3.conjugateExponent r = (r - 1) / r by
    rw [O3.conjugateExponent_eq]
    field_simp [hr0, hr10]]
  rw [show (r - 1) / r = (1 / r) * (r - 1) by ring]
  exact Real.rpow_mul hbase _ _
end V7.Stage5AboveTwoLower.S5AFinalRepair
