-- Prove2me | Definitions.hex_d0.hex_55.Def_row23_rh_supp_RHLowSlabTwentyFirstFinal
-- name    : row23_rh_supp_RHLowSlabTwentyFirstFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:25:37.770567+00:00
-- url     : https://prove2.me/theorems/d055d4e9-e12a-4a21-8010-29ffe59ed9e7
-- title:
--   Row 23 RH support: RHLowSlabTwentyFirstFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_17.hex_fb.Def_row23_rh_supp_RHLowSlabTwentyFirstPilot
import Definitions.hex_46.hex_4e.Def_row23_rh_supp_RHLowSlabTwentyFirstCell01
import Definitions.hex_b6.hex_57.Def_row23_rh_supp_RHLowSlabTwentyFirstCell02
import Definitions.hex_00.hex_37.Def_row23_rh_supp_RHLowSlabTwentyFirstCell03
import Definitions.hex_0d.hex_d8.Def_row23_rh_supp_RHLowSlabTwentyFirstCell04
import Definitions.hex_dc.hex_e0.Def_row23_rh_supp_RHLowSlabTwentyFirstCell05
import Definitions.hex_5f.hex_c2.Def_row23_rh_supp_RHLowSlabTwentyFirstCell06
import Definitions.hex_d2.hex_68.Def_row23_rh_supp_RHLowSlabTwentyFirstCell07
import Definitions.hex_d2.hex_a2.Def_row23_rh_supp_RHLowSlabTwentyFirstCell08
import Definitions.hex_d2.hex_5f.Def_row23_rh_supp_RHLowSlabTwentyFirstCell09
import Definitions.hex_1c.hex_4b.Def_row23_rh_supp_RHLowSlabTwentyFirstCell10
import Definitions.hex_7a.hex_ba.Def_row23_rh_supp_RHLowSlabTwentyFirstCell11
import Definitions.hex_bb.hex_aa.Def_row23_rh_supp_RHLowSlabTwentyFirstCell12
import Definitions.hex_b8.hex_65.Def_row23_rh_supp_RHLowSlabTwentyFirstCell13
import Definitions.hex_84.hex_ed.Def_row23_rh_supp_RHLowSlabTwentyFirstCell14
import Definitions.hex_09.hex_93.Def_row23_rh_supp_RHLowSlabTwentyFirstCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabTwentyFirstPilot
theorem slab_clear : EdgeClearGlue.SlabClear (221 / 32 : ℝ) (222 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (221 / 32 : ℝ) := by
    change (Q.frac 221 32).val = _
    exact Q.cv_frac 221 32
  have hhi : slab.hi.val = (222 / 32 : ℝ) := by
    change (Q.add (Q.frac 221 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 221 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabTwentyFirstPilot
#print axioms RHLowSlabTwentyFirstPilot.slab_clear


