-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.fifth_volume_constant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:33:17.905227+00:00
-- url     : https://prove2.me/submissions/189b77b0-c0e4-46eb-bc3e-dce51f701ee1

import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Theorems.hex_f3.hex_7b.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_exists_far_point
import Theorems.hex_d7.hex_76.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_norm_coord_le_of_ball
import Theorems.hex_5a.hex_33.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_not_mem_coordDiv_of
import Theorems.hex_08.hex_6d.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_rLoc_ge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}
namespace ReciprocityTheory.AnForm.P.RegularChartScaling
theorem _root_.solution {S : Finset (Fin D)} (m : Fin D → ℕ) {u : (Fin D → ℂ) → ℝ} {R C₅ : ℝ}
    (hR2 : R ≤ 2) (hR : 1 < R)
    (hb : ∀ z ∈ ball (0 : Fin D → ℂ) R \ coordDiv S, -C₅ * Real.log (rLoc S m z) ≤ u z ∧ u z ≤ C₅) :
    0 ≤ C₅ := by
  obtain ⟨x, hx, hf, hn⟩ := exists_far_point (0 : Fin D → ℂ) (s := 1 / 2) (by norm_num)
  have hxB : x ∈ ball (0 : Fin D → ℂ) R := by rw [mem_ball_zero_iff]; simp at hn; linarith
  have hxA := not_mem_coordDiv_of (S := S) (by norm_num : (0 : ℝ) < 1 / 2) hf
  obtain ⟨h1, h2⟩ := hb x ⟨hxB, hxA⟩
  have h3 : 1 ≤ Real.log (rLoc S m x) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (rLoc_ge S m (norm_coord_le_of_ball hR2 hxB))
  nlinarith
end ReciprocityTheory.AnForm.P.RegularChartScaling
