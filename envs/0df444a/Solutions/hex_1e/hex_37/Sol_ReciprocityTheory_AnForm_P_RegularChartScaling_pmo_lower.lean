-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.pmo_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:14:46.385439+00:00
-- url     : https://prove2.me/submissions/c75e8599-ae8f-490a-896c-551d3dce8abb

import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB
import Theorems.hex_29.hex_4d.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_rLoc_pos
import Theorems.hex_d7.hex_76.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_norm_coord_le_of_ball
import Theorems.hex_5d.hex_c2.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_rLoc_le_far
import Theorems.hex_62.hex_43.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_le_pmo
import Theorems.hex_f3.hex_7b.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_exists_far_point
import Theorems.hex_5a.hex_33.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_not_mem_coordDiv_of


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
variable {S : Finset (Fin D)} {u : (Fin D → ℂ) → ℝ} {R C₅ : ℝ}
namespace ReciprocityTheory.AnForm.P.RegularChartScaling
theorem _root_.solution (hR : R ≤ 2) (hC₅ : 0 ≤ C₅) (m : Fin D → ℕ)
    (hb : ∀ z ∈ ball (0 : Fin D → ℂ) R \ coordDiv S, -C₅ * Real.log (rLoc S m z) ≤ u z ∧ u z ≤ C₅)
    {z : Fin D → ℂ} {s : ℝ} (hs : 0 < s) (hsR : closedBall z s ⊆ ball 0 R) :
    -C₅ * Real.log (Real.exp 1 + mTot S m * Real.log (4 / s ^ 2)) ≤ pmoff S u z s := by
  obtain ⟨x, hx, hf, -⟩ := exists_far_point z hs
  have hxA : x ∉ coordDiv S := not_mem_coordDiv_of hs hf
  have hxB : x ∈ ball (0 : Fin D → ℂ) R := hsR hx
  refine le_trans ?_ (le_pmo (fun y hy => (hb y hy).2) hsR ⟨hx, hxA⟩)
  refine le_trans ?_ (hb x ⟨hxB, hxA⟩).1
  have h1 := rLoc_pos S m (norm_coord_le_of_ball hR hxB)
  have h2 := rLoc_le_far S m hs hf
  have : Real.log (rLoc S m x) ≤ Real.log (Real.exp 1 + mTot S m * Real.log (4 / s ^ 2)) :=
    Real.log_le_log h1 h2
  nlinarith
end ReciprocityTheory.AnForm.P.RegularChartScaling
