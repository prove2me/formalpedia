-- Prove2me | Definitions.hex_c1.hex_1a.Def_row23_rh_supp_RHLowSlabTwentyThirdFinal
-- name    : row23_rh_supp_RHLowSlabTwentyThirdFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:33:49.753428+00:00
-- url     : https://prove2.me/theorems/c11acd4e-bdc5-48c4-860b-3348d102ed68
-- title:
--   Row 23 RH support: RHLowSlabTwentyThirdFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_7a.hex_ae.Def_row23_rh_supp_RHLowSlabTwentyThirdPilot
import Definitions.hex_4d.hex_91.Def_row23_rh_supp_RHLowSlabTwentyThirdCell01
import Definitions.hex_de.hex_9e.Def_row23_rh_supp_RHLowSlabTwentyThirdCell02
import Definitions.hex_e0.hex_c1.Def_row23_rh_supp_RHLowSlabTwentyThirdCell03
import Definitions.hex_bc.hex_8f.Def_row23_rh_supp_RHLowSlabTwentyThirdCell04
import Definitions.hex_6b.hex_8c.Def_row23_rh_supp_RHLowSlabTwentyThirdCell05
import Definitions.hex_03.hex_ff.Def_row23_rh_supp_RHLowSlabTwentyThirdCell06
import Definitions.hex_eb.hex_9e.Def_row23_rh_supp_RHLowSlabTwentyThirdCell07
import Definitions.hex_7e.hex_97.Def_row23_rh_supp_RHLowSlabTwentyThirdCell08
import Definitions.hex_32.hex_bc.Def_row23_rh_supp_RHLowSlabTwentyThirdCell09
import Definitions.hex_ef.hex_4e.Def_row23_rh_supp_RHLowSlabTwentyThirdCell10
import Definitions.hex_cf.hex_96.Def_row23_rh_supp_RHLowSlabTwentyThirdCell11
import Definitions.hex_9b.hex_84.Def_row23_rh_supp_RHLowSlabTwentyThirdCell12
import Definitions.hex_2f.hex_bd.Def_row23_rh_supp_RHLowSlabTwentyThirdCell13
import Definitions.hex_bb.hex_91.Def_row23_rh_supp_RHLowSlabTwentyThirdCell14
import Definitions.hex_a5.hex_5a.Def_row23_rh_supp_RHLowSlabTwentyThirdCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabTwentyThirdPilot
theorem slab_clear : EdgeClearGlue.SlabClear (223 / 32 : ℝ) (224 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (223 / 32 : ℝ) := by
    change (Q.frac 223 32).val = _
    exact Q.cv_frac 223 32
  have hhi : slab.hi.val = (224 / 32 : ℝ) := by
    change (Q.add (Q.frac 223 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 223 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabTwentyThirdPilot
#print axioms RHLowSlabTwentyThirdPilot.slab_clear


