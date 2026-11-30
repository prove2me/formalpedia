-- Prove2me | Definitions.hex_6d.hex_6d.Def_row23_rh_supp_RHLowSlabThirteenthFinal
-- name    : row23_rh_supp_RHLowSlabThirteenthFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T21:00:45.821465+00:00
-- url     : https://prove2.me/theorems/6d6daf67-7ea3-4357-85d9-dba199dd73fc
-- title:
--   Row 23 RH support: RHLowSlabThirteenthFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_aa.hex_1b.Def_row23_rh_supp_RHLowSlabThirteenthPilot
import Definitions.hex_13.hex_b1.Def_row23_rh_supp_RHLowSlabThirteenthCell01
import Definitions.hex_72.hex_c0.Def_row23_rh_supp_RHLowSlabThirteenthCell02
import Definitions.hex_3c.hex_20.Def_row23_rh_supp_RHLowSlabThirteenthCell03
import Definitions.hex_96.hex_5b.Def_row23_rh_supp_RHLowSlabThirteenthCell04
import Definitions.hex_8c.hex_02.Def_row23_rh_supp_RHLowSlabThirteenthCell05
import Definitions.hex_5d.hex_71.Def_row23_rh_supp_RHLowSlabThirteenthCell06
import Definitions.hex_57.hex_a3.Def_row23_rh_supp_RHLowSlabThirteenthCell07
import Definitions.hex_d3.hex_f4.Def_row23_rh_supp_RHLowSlabThirteenthCell08
import Definitions.hex_5a.hex_06.Def_row23_rh_supp_RHLowSlabThirteenthCell09
import Definitions.hex_48.hex_9a.Def_row23_rh_supp_RHLowSlabThirteenthCell10
import Definitions.hex_95.hex_2a.Def_row23_rh_supp_RHLowSlabThirteenthCell11
import Definitions.hex_d4.hex_cd.Def_row23_rh_supp_RHLowSlabThirteenthCell12
import Definitions.hex_ad.hex_28.Def_row23_rh_supp_RHLowSlabThirteenthCell13
import Definitions.hex_4f.hex_01.Def_row23_rh_supp_RHLowSlabThirteenthCell14
import Definitions.hex_ff.hex_54.Def_row23_rh_supp_RHLowSlabThirteenthCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabThirteenthPilot
theorem slab_clear : EdgeClearGlue.SlabClear (213 / 32 : ℝ) (214 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (213 / 32 : ℝ) := by
    change (Q.frac 213 32).val = _
    exact Q.cv_frac 213 32
  have hhi : slab.hi.val = (214 / 32 : ℝ) := by
    change (Q.add (Q.frac 213 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 213 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabThirteenthPilot
#print axioms RHLowSlabThirteenthPilot.slab_clear


