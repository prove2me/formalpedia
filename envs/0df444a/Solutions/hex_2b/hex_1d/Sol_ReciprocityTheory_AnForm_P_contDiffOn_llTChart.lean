-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.contDiffOn_llTChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:40.758302+00:00
-- url     : https://prove2.me/submissions/63245673-7701-478d-9790-b24561f2610f

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_eb.hex_a8.Thm_ReciprocityTheory_AnForm_P_contDiffOn_llwChart
import Theorems.hex_f2.hex_d4.Thm_ReciprocityTheory_AnForm_A_regMax_contDiff
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_c9.hex_f9.Thm_ReciprocityTheory_AnForm_P_eps_pos
import Theorems.hex_22.hex_6a.Thm_ReciprocityTheory_AnForm_P_finset_fin_two_eq_cases
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (t : ℝ) (ht : 0 < t) (ht0 : t ≤ T0) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun w => ReciprocityTheory.AnForm.A.regMax (epsT 1 t)
      ![-Real.log (Real.exp 1 + 2 * fsGk j (fsQ w)), -Real.log (Real.log (1 / t))])
      {w : Fin 1 → ℂ | j = 1 → w 0 ≠ 0} := by
  refine (ReciprocityTheory.AnForm.A.regMax_contDiff (ι := Fin 2) (eps_pos ht ht0)).comp_contDiffOn ?_
  refine contDiffOn_pi.2 fun i => ?_
  rcases finset_fin_two_eq_cases i with rfl | rfl
  · exact (contDiffOn_llwChart j).congr (fun w _ => by simp)
  · exact (contDiffOn_const (c := -Real.log (Real.log (1 / t)))).congr (fun w _ => by simp)
end ReciprocityTheory.AnForm.P
