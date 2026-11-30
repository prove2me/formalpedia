-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.homDensity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:25.249497+00:00
-- url     : https://prove2.me/submissions/03322f06-a87d-48bd-869f-6aeb82438967

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_17.hex_04.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDensB
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Theorems.hex_a3.hex_8f.Thm_ReciprocityTheory_AnForm_P_leviHalfLogAbs
import Theorems.hex_11.hex_67.Thm_ReciprocityTheory_AnForm_P_contDiff_detGram
import Theorems.hex_04.hex_8a.Thm_ReciprocityTheory_AnForm_P_logDetFlag_eq
import Theorems.hex_8d.hex_51.Thm_ReciprocityTheory_AnForm_P_detGram_deriv
import Theorems.hex_a2.hex_83.Thm_ReciprocityTheory_AnForm_P_detGram_levi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : HomDensityStatement := by
  intro N hd hd0 m hm w
  have hC := contDiff_detGram N hd m hm
  obtain ⟨_, h0, h1⟩ := detGram_deriv N hd m hm
  have hP : (∏ a : Fin m, hd (Fin.castLE hm a)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hd0 _
  rw [logDetFlag_eq N hd m hm, leviHalfLogAbs (detGram N hd m hm) 0 hC.contDiffAt
    (by rw [h0]; exact hP) h1 w, detGram_levi N hd hd0 m hm w, h0, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · rw [mul_comm (2 : ℝ), mul_div_mul_left _ _ hP]
    ring
  · simp
end ReciprocityTheory.AnForm.P
