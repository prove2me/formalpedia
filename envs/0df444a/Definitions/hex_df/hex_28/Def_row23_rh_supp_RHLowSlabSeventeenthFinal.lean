-- Prove2me | Definitions.hex_df.hex_28.Def_row23_rh_supp_RHLowSlabSeventeenthFinal
-- name    : row23_rh_supp_RHLowSlabSeventeenthFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:11:42.834635+00:00
-- url     : https://prove2.me/theorems/df28637f-6e0b-4c5c-86a9-d08b93b45302
-- title:
--   Row 23 RH support: RHLowSlabSeventeenthFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_5f.hex_bf.Def_row23_rh_supp_RHLowSlabSeventeenthPilot
import Definitions.hex_96.hex_63.Def_row23_rh_supp_RHLowSlabSeventeenthCell01
import Definitions.hex_34.hex_ec.Def_row23_rh_supp_RHLowSlabSeventeenthCell02
import Definitions.hex_82.hex_68.Def_row23_rh_supp_RHLowSlabSeventeenthCell03
import Definitions.hex_cc.hex_51.Def_row23_rh_supp_RHLowSlabSeventeenthCell04
import Definitions.hex_61.hex_21.Def_row23_rh_supp_RHLowSlabSeventeenthCell05
import Definitions.hex_6a.hex_ee.Def_row23_rh_supp_RHLowSlabSeventeenthCell06
import Definitions.hex_91.hex_19.Def_row23_rh_supp_RHLowSlabSeventeenthCell07
import Definitions.hex_c9.hex_c0.Def_row23_rh_supp_RHLowSlabSeventeenthCell08
import Definitions.hex_20.hex_da.Def_row23_rh_supp_RHLowSlabSeventeenthCell09
import Definitions.hex_32.hex_96.Def_row23_rh_supp_RHLowSlabSeventeenthCell10
import Definitions.hex_6a.hex_06.Def_row23_rh_supp_RHLowSlabSeventeenthCell11
import Definitions.hex_74.hex_01.Def_row23_rh_supp_RHLowSlabSeventeenthCell12
import Definitions.hex_85.hex_76.Def_row23_rh_supp_RHLowSlabSeventeenthCell13
import Definitions.hex_0b.hex_ff.Def_row23_rh_supp_RHLowSlabSeventeenthCell14
import Definitions.hex_f1.hex_8d.Def_row23_rh_supp_RHLowSlabSeventeenthCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabSeventeenthPilot
theorem slab_clear : EdgeClearGlue.SlabClear (217 / 32 : ℝ) (218 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (217 / 32 : ℝ) := by
    change (Q.frac 217 32).val = _
    exact Q.cv_frac 217 32
  have hhi : slab.hi.val = (218 / 32 : ℝ) := by
    change (Q.add (Q.frac 217 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 217 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabSeventeenthPilot
#print axioms RHLowSlabSeventeenthPilot.slab_clear


