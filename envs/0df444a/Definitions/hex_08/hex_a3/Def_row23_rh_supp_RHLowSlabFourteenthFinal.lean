-- Prove2me | Definitions.hex_08.hex_a3.Def_row23_rh_supp_RHLowSlabFourteenthFinal
-- name    : row23_rh_supp_RHLowSlabFourteenthFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-16T06:31:56.524816+00:00
-- url     : https://prove2.me/theorems/08a3ab57-517c-42b3-8db4-5d9825fb3193
-- title:
--   Row 23 RH support: RHLowSlabFourteenthFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_38.hex_a7.Def_row23_rh_supp_RHLowSlabFourteenthPilot
import Definitions.hex_b8.hex_72.Def_row23_rh_supp_RHLowSlabFourteenthCell01
import Definitions.hex_25.hex_99.Def_row23_rh_supp_RHLowSlabFourteenthCell02
import Definitions.hex_b2.hex_2d.Def_row23_rh_supp_RHLowSlabFourteenthCell03
import Definitions.hex_b4.hex_74.Def_row23_rh_supp_RHLowSlabFourteenthCell04
import Definitions.hex_e5.hex_9f.Def_row23_rh_supp_RHLowSlabFourteenthCell05
import Definitions.hex_81.hex_6d.Def_row23_rh_supp_RHLowSlabFourteenthCell06
import Definitions.hex_87.hex_70.Def_row23_rh_supp_RHLowSlabFourteenthCell07
import Definitions.hex_a4.hex_f8.Def_row23_rh_supp_RHLowSlabFourteenthCell08
import Definitions.hex_7d.hex_8a.Def_row23_rh_supp_RHLowSlabFourteenthCell09
import Definitions.hex_e2.hex_ed.Def_row23_rh_supp_RHLowSlabFourteenthCell10
import Definitions.hex_a2.hex_05.Def_row23_rh_supp_RHLowSlabFourteenthCell11
import Definitions.hex_c4.hex_5c.Def_row23_rh_supp_RHLowSlabFourteenthCell12
import Definitions.hex_16.hex_24.Def_row23_rh_supp_RHLowSlabFourteenthCell13
import Definitions.hex_73.hex_0e.Def_row23_rh_supp_RHLowSlabFourteenthCell14
import Definitions.hex_4b.hex_b6.Def_row23_rh_supp_RHLowSlabFourteenthCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabFourteenthPilot
theorem slab_clear : EdgeClearGlue.SlabClear (214 / 32 : ℝ) (215 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (214 / 32 : ℝ) := by
    change (Q.frac 214 32).val = _
    exact Q.cv_frac 214 32
  have hhi : slab.hi.val = (215 / 32 : ℝ) := by
    change (Q.add (Q.frac 214 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 214 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabFourteenthPilot
#print axioms RHLowSlabFourteenthPilot.slab_clear


