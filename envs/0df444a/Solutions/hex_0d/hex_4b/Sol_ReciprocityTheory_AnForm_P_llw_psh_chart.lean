-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.llw_psh_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:41.281156+00:00
-- url     : https://prove2.me/submissions/6601cb11-8315-4186-89b0-eec92e2fac1c

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_73.hex_b1.Thm_P2M_ReciprocityTheory_AnForm_P_fsPot_chart__d3e5fdd5c6a3
import Theorems.hex_e5.hex_8b.Thm_ReciprocityTheory_AnForm_P_isOpen_goodSet
import Theorems.hex_05.hex_b3.Thm_ReciprocityTheory_AnForm_P_levi_combo_nonneg
import Theorems.hex_85.hex_69.Thm_ReciprocityTheory_AnForm_P_projectiveLineLogLog_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (x : OnePoint ℂ) (j : Fin 2) (y : Fin 1 → ℂ)
    (hy : y ∈ (p1.chart j).target ∩ (p1.chart j).symm ⁻¹' fsPot.U x)
    (hyj : j = 1 → y 0 ≠ 0) (v : Fin 1 → ℂ) :
    0 ≤ levi (fun w => fsPot.φ x ((p1.chart j).symm w) + llw ((p1.chart j).symm w)) y v := by
  obtain ⟨k, hφw, hk⟩ := fsPot_chart' x j
  have hDo : IsOpen ((p1.chart j).target ∩ (p1.chart j).symm ⁻¹' fsPot.U x) :=
    (p1.chart j).isOpen_inter_preimage_symm (fsPot.isOpen_U x)
  have hNo := hDo.inter (isOpen_goodSet j)
  refine levi_combo_nonneg (a := 1) (b := 0) le_rfl k j (hk y hy) hyj ?_ v
  filter_upwards [hNo.mem_nhds ⟨hy, hyj⟩] with w hw
  rw [hφw, projectiveLineLogLog_chart j w hw.2]
  ring
end ReciprocityTheory.AnForm.P
