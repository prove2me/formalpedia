-- Prove2me | Definitions.hex_a8.hex_89.Def_row23_rh_supp_RHLowSlabEighteenthFinal
-- name    : row23_rh_supp_RHLowSlabEighteenthFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:14:45.393332+00:00
-- url     : https://prove2.me/theorems/a88950c1-7678-4bb7-ad44-63b79d5ef8c5
-- title:
--   Row 23 RH support: RHLowSlabEighteenthFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_67.hex_e7.Def_row23_rh_supp_RHLowSlabEighteenthPilot
import Definitions.hex_90.hex_04.Def_row23_rh_supp_RHLowSlabEighteenthCell01
import Definitions.hex_02.hex_c8.Def_row23_rh_supp_RHLowSlabEighteenthCell02
import Definitions.hex_4d.hex_dc.Def_row23_rh_supp_RHLowSlabEighteenthCell03
import Definitions.hex_5c.hex_a1.Def_row23_rh_supp_RHLowSlabEighteenthCell04
import Definitions.hex_fb.hex_c4.Def_row23_rh_supp_RHLowSlabEighteenthCell05
import Definitions.hex_f9.hex_f8.Def_row23_rh_supp_RHLowSlabEighteenthCell06
import Definitions.hex_52.hex_6a.Def_row23_rh_supp_RHLowSlabEighteenthCell07
import Definitions.hex_17.hex_2f.Def_row23_rh_supp_RHLowSlabEighteenthCell08
import Definitions.hex_8a.hex_7e.Def_row23_rh_supp_RHLowSlabEighteenthCell09
import Definitions.hex_08.hex_65.Def_row23_rh_supp_RHLowSlabEighteenthCell10
import Definitions.hex_09.hex_b3.Def_row23_rh_supp_RHLowSlabEighteenthCell11
import Definitions.hex_e2.hex_03.Def_row23_rh_supp_RHLowSlabEighteenthCell12
import Definitions.hex_37.hex_92.Def_row23_rh_supp_RHLowSlabEighteenthCell13
import Definitions.hex_a7.hex_d2.Def_row23_rh_supp_RHLowSlabEighteenthCell14
import Definitions.hex_88.hex_b7.Def_row23_rh_supp_RHLowSlabEighteenthCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabEighteenthPilot
theorem slab_clear : EdgeClearGlue.SlabClear (218 / 32 : ℝ) (219 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (218 / 32 : ℝ) := by
    change (Q.frac 218 32).val = _
    exact Q.cv_frac 218 32
  have hhi : slab.hi.val = (219 / 32 : ℝ) := by
    change (Q.add (Q.frac 218 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 218 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabEighteenthPilot
#print axioms RHLowSlabEighteenthPilot.slab_clear


