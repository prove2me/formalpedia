-- Prove2me | Definitions.hex_03.hex_5d.Def_row23_rh_supp_RHLowSlabFourthFinal
-- name    : row23_rh_supp_RHLowSlabFourthFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:23:18.415997+00:00
-- url     : https://prove2.me/theorems/035d3f0c-36f7-454c-9661-9deebceecfd2
-- title:
--   Row 23 RH support: RHLowSlabFourthFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_f9.hex_0d.Def_row23_rh_supp_RHLowSlabFourthPilot
import Definitions.hex_5e.hex_6c.Def_row23_rh_supp_RHLowSlabFourthCell01
import Definitions.hex_f5.hex_87.Def_row23_rh_supp_RHLowSlabFourthCell02
import Definitions.hex_ac.hex_c2.Def_row23_rh_supp_RHLowSlabFourthCell03
import Definitions.hex_d8.hex_a8.Def_row23_rh_supp_RHLowSlabFourthCell04
import Definitions.hex_e3.hex_78.Def_row23_rh_supp_RHLowSlabFourthCell05
import Definitions.hex_1b.hex_da.Def_row23_rh_supp_RHLowSlabFourthCell06
import Definitions.hex_5e.hex_02.Def_row23_rh_supp_RHLowSlabFourthCell07
import Definitions.hex_2b.hex_bb.Def_row23_rh_supp_RHLowSlabFourthCell08
import Definitions.hex_ad.hex_dd.Def_row23_rh_supp_RHLowSlabFourthCell09
import Definitions.hex_72.hex_98.Def_row23_rh_supp_RHLowSlabFourthCell10
import Definitions.hex_a0.hex_82.Def_row23_rh_supp_RHLowSlabFourthCell11
import Definitions.hex_3d.hex_b6.Def_row23_rh_supp_RHLowSlabFourthCell12
import Definitions.hex_ae.hex_01.Def_row23_rh_supp_RHLowSlabFourthCell13
import Definitions.hex_5d.hex_55.Def_row23_rh_supp_RHLowSlabFourthCell14
import Definitions.hex_a3.hex_5c.Def_row23_rh_supp_RHLowSlabFourthCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabFourthPilot
theorem slab_clear : EdgeClearGlue.SlabClear (51 / 8 : ℝ) (205 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (51 / 8 : ℝ) := by
    change (Q.frac 51 8).val = _
    exact Q.cv_frac 51 8
  have hhi : slab.hi.val = (205 / 32 : ℝ) := by
    change (Q.add (Q.frac 51 8) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 51 8) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabFourthPilot
#print axioms RHLowSlabFourthPilot.slab_clear


