-- Prove2me | Definitions.hex_2e.hex_8e.Def_row23_rh_supp_RHLowSlabFifteenthFinal
-- name    : row23_rh_supp_RHLowSlabFifteenthFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-16T06:34:39.313377+00:00
-- url     : https://prove2.me/theorems/2e8eea75-c530-46a2-addb-c9787e3be2bc
-- title:
--   Row 23 RH support: RHLowSlabFifteenthFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_ff.hex_2a.Def_row23_rh_supp_RHLowSlabFifteenthPilot
import Definitions.hex_44.hex_d1.Def_row23_rh_supp_RHLowSlabFifteenthCell01
import Definitions.hex_0d.hex_30.Def_row23_rh_supp_RHLowSlabFifteenthCell02
import Definitions.hex_34.hex_d5.Def_row23_rh_supp_RHLowSlabFifteenthCell03
import Definitions.hex_98.hex_23.Def_row23_rh_supp_RHLowSlabFifteenthCell04
import Definitions.hex_18.hex_af.Def_row23_rh_supp_RHLowSlabFifteenthCell05
import Definitions.hex_34.hex_aa.Def_row23_rh_supp_RHLowSlabFifteenthCell06
import Definitions.hex_06.hex_d2.Def_row23_rh_supp_RHLowSlabFifteenthCell07
import Definitions.hex_93.hex_df.Def_row23_rh_supp_RHLowSlabFifteenthCell08
import Definitions.hex_9f.hex_76.Def_row23_rh_supp_RHLowSlabFifteenthCell09
import Definitions.hex_0d.hex_2c.Def_row23_rh_supp_RHLowSlabFifteenthCell10
import Definitions.hex_38.hex_84.Def_row23_rh_supp_RHLowSlabFifteenthCell11
import Definitions.hex_f8.hex_2e.Def_row23_rh_supp_RHLowSlabFifteenthCell12
import Definitions.hex_4e.hex_95.Def_row23_rh_supp_RHLowSlabFifteenthCell13
import Definitions.hex_84.hex_72.Def_row23_rh_supp_RHLowSlabFifteenthCell14
import Definitions.hex_22.hex_5b.Def_row23_rh_supp_RHLowSlabFifteenthCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabFifteenthPilot
theorem slab_clear : EdgeClearGlue.SlabClear (215 / 32 : ℝ) (216 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (215 / 32 : ℝ) := by
    change (Q.frac 215 32).val = _
    exact Q.cv_frac 215 32
  have hhi : slab.hi.val = (216 / 32 : ℝ) := by
    change (Q.add (Q.frac 215 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 215 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabFifteenthPilot
#print axioms RHLowSlabFifteenthPilot.slab_clear


