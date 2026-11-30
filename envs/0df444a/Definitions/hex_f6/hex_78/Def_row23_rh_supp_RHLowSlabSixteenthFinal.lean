-- Prove2me | Definitions.hex_f6.hex_78.Def_row23_rh_supp_RHLowSlabSixteenthFinal
-- name    : row23_rh_supp_RHLowSlabSixteenthFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:08:36.788855+00:00
-- url     : https://prove2.me/theorems/f6783a23-f9d9-4a43-aec0-7aecc374b46b
-- title:
--   Row 23 RH support: RHLowSlabSixteenthFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_2d.hex_81.Def_row23_rh_supp_RHLowSlabSixteenthPilot
import Definitions.hex_7b.hex_a7.Def_row23_rh_supp_RHLowSlabSixteenthCell01
import Definitions.hex_91.hex_cc.Def_row23_rh_supp_RHLowSlabSixteenthCell02
import Definitions.hex_08.hex_c1.Def_row23_rh_supp_RHLowSlabSixteenthCell03
import Definitions.hex_f4.hex_4d.Def_row23_rh_supp_RHLowSlabSixteenthCell04
import Definitions.hex_27.hex_94.Def_row23_rh_supp_RHLowSlabSixteenthCell05
import Definitions.hex_b5.hex_5f.Def_row23_rh_supp_RHLowSlabSixteenthCell06
import Definitions.hex_06.hex_63.Def_row23_rh_supp_RHLowSlabSixteenthCell07
import Definitions.hex_3e.hex_66.Def_row23_rh_supp_RHLowSlabSixteenthCell08
import Definitions.hex_7b.hex_23.Def_row23_rh_supp_RHLowSlabSixteenthCell09
import Definitions.hex_9a.hex_66.Def_row23_rh_supp_RHLowSlabSixteenthCell10
import Definitions.hex_52.hex_b2.Def_row23_rh_supp_RHLowSlabSixteenthCell11
import Definitions.hex_0a.hex_07.Def_row23_rh_supp_RHLowSlabSixteenthCell12
import Definitions.hex_0e.hex_ea.Def_row23_rh_supp_RHLowSlabSixteenthCell13
import Definitions.hex_07.hex_f7.Def_row23_rh_supp_RHLowSlabSixteenthCell14
import Definitions.hex_30.hex_bc.Def_row23_rh_supp_RHLowSlabSixteenthCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabSixteenthPilot
theorem slab_clear : EdgeClearGlue.SlabClear (216 / 32 : ℝ) (217 / 32 : ℝ) := by
  have hc : ∀ j, j < slab.m → Arb4.cellOK slab j = true := by
    intro j hj
    have hm : slab.m = 16 := rfl
    rw [hm] at hj
    interval_cases j
    · exact cell0_checked
    · exact cell01_checked
    · exact cell02_checked
    · exact cell03_checked
    · exact cell04_checked
    · exact cell05_checked
    · exact cell06_checked
    · exact cell07_checked
    · exact cell08_checked
    · exact cell09_checked
    · exact cell10_checked
    · exact cell11_checked
    · exact cell12_checked
    · exact cell13_checked
    · exact cell14_checked
    · exact cell15_checked
  have hok : Arb4.slabOK slab = true := by
    simp only [Arb4.slabOK, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    exact ⟨head_checked, hc⟩
  have h := Arb4.slabOK_sound slab hok
  have hlo : slab.lo.val = (216 / 32 : ℝ) := by
    change (Q.frac 216 32).val = _
    exact Q.cv_frac 216 32
  have hhi : slab.hi.val = (217 / 32 : ℝ) := by
    change (Q.add (Q.frac 216 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 216 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabSixteenthPilot
#print axioms RHLowSlabSixteenthPilot.slab_clear


