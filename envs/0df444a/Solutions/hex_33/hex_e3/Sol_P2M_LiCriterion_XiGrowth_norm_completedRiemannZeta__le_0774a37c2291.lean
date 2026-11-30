-- Prove2me | solution 1 for P2M_LiCriterion_XiGrowth_norm_completedRiemannZeta__le_0774a37c2291
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:12:18.810803+00:00
-- url     : https://prove2.me/submissions/1065e36f-206c-4f22-958f-6e6611245b75

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_4c.hex_44.Thm_P2M_LiCriterion_XiGrowth_completedRiemannZeta__eq_mellin_47f98d689ccb
import Theorems.hex_5c.hex_a3.Thm_LiCriterion_XiGrowth_bnd_mono
import Theorems.hex_62.hex_de.Thm_LiCriterion_XiGrowth_norm_mellin_le_bnd
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x))) (z : ℂ) :
    ‖completedRiemannZeta₀ z‖ ≤ bnd C p ‖z‖ := by
  rw [completedRiemannZeta₀_eq_mellin, norm_div]
  have h := norm_mellin_le_bnd hC hp hker (z / 2)
  have hnorm : ‖z / 2‖ = ‖z‖ / 2 := by simp
  rw [hnorm] at h
  have hmono : bnd C p (‖z‖ / 2) ≤ bnd C p ‖z‖ :=
    bnd_mono hC hp (by positivity) (by linarith [norm_nonneg z])
  have h2 : ‖(2:ℂ)‖ = 2 := by simp
  rw [h2]
  have : ‖mellin PR.f_modif (z/2)‖ / 2 ≤ bnd C p ‖z‖ / 2 := by
    apply div_le_div_of_nonneg_right (le_trans h hmono) (by norm_num)
  refine le_trans this ?_
  have hb : 0 ≤ bnd C p ‖z‖ := by unfold bnd; positivity
  linarith
end LiCriterion.XiGrowth
