-- Prove2me | Definitions.hex_3b.hex_96.Def_row23_rh_supp_RHLowSlabTwentiethFinal
-- name    : row23_rh_supp_RHLowSlabTwentiethFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:21:46.066255+00:00
-- url     : https://prove2.me/theorems/3b96a232-1856-47d5-b84c-eeb82f10f26a
-- title:
--   Row 23 RH support: RHLowSlabTwentiethFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_72.hex_d0.Def_row23_rh_supp_RHLowSlabTwentiethPilot
import Definitions.hex_3d.hex_61.Def_row23_rh_supp_RHLowSlabTwentiethCell01
import Definitions.hex_fd.hex_5b.Def_row23_rh_supp_RHLowSlabTwentiethCell02
import Definitions.hex_98.hex_aa.Def_row23_rh_supp_RHLowSlabTwentiethCell03
import Definitions.hex_6e.hex_70.Def_row23_rh_supp_RHLowSlabTwentiethCell04
import Definitions.hex_f0.hex_8d.Def_row23_rh_supp_RHLowSlabTwentiethCell05
import Definitions.hex_d8.hex_12.Def_row23_rh_supp_RHLowSlabTwentiethCell06
import Definitions.hex_f5.hex_ba.Def_row23_rh_supp_RHLowSlabTwentiethCell07
import Definitions.hex_42.hex_58.Def_row23_rh_supp_RHLowSlabTwentiethCell08
import Definitions.hex_9d.hex_5c.Def_row23_rh_supp_RHLowSlabTwentiethCell09
import Definitions.hex_17.hex_d5.Def_row23_rh_supp_RHLowSlabTwentiethCell10
import Definitions.hex_a8.hex_9b.Def_row23_rh_supp_RHLowSlabTwentiethCell11
import Definitions.hex_49.hex_c3.Def_row23_rh_supp_RHLowSlabTwentiethCell12
import Definitions.hex_ba.hex_79.Def_row23_rh_supp_RHLowSlabTwentiethCell13
import Definitions.hex_33.hex_a6.Def_row23_rh_supp_RHLowSlabTwentiethCell14
import Definitions.hex_d6.hex_81.Def_row23_rh_supp_RHLowSlabTwentiethCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabTwentiethPilot
theorem slab_clear : EdgeClearGlue.SlabClear (220 / 32 : ℝ) (221 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (220 / 32 : ℝ) := by
    change (Q.frac 220 32).val = _
    exact Q.cv_frac 220 32
  have hhi : slab.hi.val = (221 / 32 : ℝ) := by
    change (Q.add (Q.frac 220 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 220 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabTwentiethPilot
#print axioms RHLowSlabTwentiethPilot.slab_clear


