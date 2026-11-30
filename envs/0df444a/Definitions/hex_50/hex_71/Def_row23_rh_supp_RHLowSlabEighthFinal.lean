-- Prove2me | Definitions.hex_50.hex_71.Def_row23_rh_supp_RHLowSlabEighthFinal
-- name    : row23_rh_supp_RHLowSlabEighthFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:39:35.518948+00:00
-- url     : https://prove2.me/theorems/50715228-4d6f-4b4b-a30e-88c050657ed9
-- title:
--   Row 23 RH support: RHLowSlabEighthFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_57.hex_7c.Def_row23_rh_supp_RHLowSlabEighthPilot
import Definitions.hex_42.hex_b6.Def_row23_rh_supp_RHLowSlabEighthCell01
import Definitions.hex_21.hex_67.Def_row23_rh_supp_RHLowSlabEighthCell02
import Definitions.hex_aa.hex_f7.Def_row23_rh_supp_RHLowSlabEighthCell03
import Definitions.hex_cb.hex_23.Def_row23_rh_supp_RHLowSlabEighthCell04
import Definitions.hex_45.hex_2d.Def_row23_rh_supp_RHLowSlabEighthCell05
import Definitions.hex_88.hex_ad.Def_row23_rh_supp_RHLowSlabEighthCell06
import Definitions.hex_c3.hex_57.Def_row23_rh_supp_RHLowSlabEighthCell07
import Definitions.hex_9f.hex_cb.Def_row23_rh_supp_RHLowSlabEighthCell08
import Definitions.hex_62.hex_0b.Def_row23_rh_supp_RHLowSlabEighthCell09
import Definitions.hex_c3.hex_4e.Def_row23_rh_supp_RHLowSlabEighthCell10
import Definitions.hex_df.hex_67.Def_row23_rh_supp_RHLowSlabEighthCell11
import Definitions.hex_07.hex_17.Def_row23_rh_supp_RHLowSlabEighthCell12
import Definitions.hex_36.hex_c9.Def_row23_rh_supp_RHLowSlabEighthCell13
import Definitions.hex_38.hex_b5.Def_row23_rh_supp_RHLowSlabEighthCell14
import Definitions.hex_2c.hex_60.Def_row23_rh_supp_RHLowSlabEighthCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabEighthPilot
theorem slab_clear : EdgeClearGlue.SlabClear (208 / 32 : ℝ) (209 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (208 / 32 : ℝ) := by
    change (Q.frac 208 32).val = _
    exact Q.cv_frac 208 32
  have hhi : slab.hi.val = (209 / 32 : ℝ) := by
    change (Q.add (Q.frac 208 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 208 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabEighthPilot
#print axioms RHLowSlabEighthPilot.slab_clear


