-- Prove2me | Definitions.hex_4d.hex_c5.Def_row23_rh_supp_RHLowSlabTwentySecondFinal
-- name    : row23_rh_supp_RHLowSlabTwentySecondFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:30:06.583966+00:00
-- url     : https://prove2.me/theorems/4dc51cd2-29ac-4323-b7bd-448b19c5813f
-- title:
--   Row 23 RH support: RHLowSlabTwentySecondFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_39.hex_a3.Def_row23_rh_supp_RHLowSlabTwentySecondPilot
import Definitions.hex_02.hex_48.Def_row23_rh_supp_RHLowSlabTwentySecondCell01
import Definitions.hex_9d.hex_b5.Def_row23_rh_supp_RHLowSlabTwentySecondCell02
import Definitions.hex_85.hex_8c.Def_row23_rh_supp_RHLowSlabTwentySecondCell03
import Definitions.hex_68.hex_39.Def_row23_rh_supp_RHLowSlabTwentySecondCell04
import Definitions.hex_97.hex_a2.Def_row23_rh_supp_RHLowSlabTwentySecondCell05
import Definitions.hex_13.hex_90.Def_row23_rh_supp_RHLowSlabTwentySecondCell06
import Definitions.hex_6c.hex_de.Def_row23_rh_supp_RHLowSlabTwentySecondCell07
import Definitions.hex_35.hex_c3.Def_row23_rh_supp_RHLowSlabTwentySecondCell08
import Definitions.hex_c9.hex_8f.Def_row23_rh_supp_RHLowSlabTwentySecondCell09
import Definitions.hex_04.hex_25.Def_row23_rh_supp_RHLowSlabTwentySecondCell10
import Definitions.hex_f5.hex_49.Def_row23_rh_supp_RHLowSlabTwentySecondCell11
import Definitions.hex_16.hex_f0.Def_row23_rh_supp_RHLowSlabTwentySecondCell12
import Definitions.hex_0c.hex_18.Def_row23_rh_supp_RHLowSlabTwentySecondCell13
import Definitions.hex_9b.hex_9a.Def_row23_rh_supp_RHLowSlabTwentySecondCell14
import Definitions.hex_8b.hex_a5.Def_row23_rh_supp_RHLowSlabTwentySecondCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabTwentySecondPilot
theorem slab_clear : EdgeClearGlue.SlabClear (222 / 32 : ℝ) (223 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (222 / 32 : ℝ) := by
    change (Q.frac 222 32).val = _
    exact Q.cv_frac 222 32
  have hhi : slab.hi.val = (223 / 32 : ℝ) := by
    change (Q.add (Q.frac 222 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 222 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabTwentySecondPilot
#print axioms RHLowSlabTwentySecondPilot.slab_clear


