-- Prove2me | solution 1 for O3.Stage8EuclideanMinimizer.euclideanPsi_add_linearization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:16:34.433313+00:00
-- url     : https://prove2.me/submissions/607f55bd-6ab0-4a72-9d36-7c6187603aab

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_85.hex_a1.Def_O3_Stage8EuclideanMinimizer
import Theorems.hex_27.hex_c8.Thm_O3_Stage8EuclideanMinimizer_pairing_sub_decomposition
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_d5.hex_67.Thm_O3_Stage2RouteD_pairing_add_left
import Theorems.hex_b9.hex_6c.Thm_O3_Stage2RouteD_pairing_smul_left
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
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
open O3.Stage8EuclideanMinimizer
namespace O3.Stage8EuclideanMinimizer
theorem _root_.solution {M a fy : ℝ} {d : ℕ}
    (x₀ s g y : Point d) (c : ℝ) (x : Point d) :
    euclideanPsi M x₀ s c x + a * (fy + pairing g (x - y)) =
      euclideanPsi M x₀ (s + a • g)
        (c + a * (fy + pairing g (x₀ - y))) x := by
  unfold euclideanPsi
  simp only [Stage2RouteD.pairing_add_left, Stage2RouteD.pairing_smul_left]
  have hsplit : pairing g (x - y) =
      pairing g (x₀ - y) + pairing g (x - x₀) := by
    exact pairing_sub_decomposition g x x₀ y
  rw [hsplit]
  ring
end O3.Stage8EuclideanMinimizer
