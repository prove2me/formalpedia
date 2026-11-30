-- Prove2me | Definitions.hex_d1.hex_8e.Def_row23_rh_supp_RHLowSlabEleventhFinal
-- name    : row23_rh_supp_RHLowSlabEleventhFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:52:12.152566+00:00
-- url     : https://prove2.me/theorems/d18ebbd6-0e78-4ccd-a70e-ab5825c9a5c2
-- title:
--   Row 23 RH support: RHLowSlabEleventhFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_ed.hex_ed.Def_row23_rh_supp_RHLowSlabEleventhPilot
import Definitions.hex_8e.hex_a6.Def_row23_rh_supp_RHLowSlabEleventhCell01
import Definitions.hex_9a.hex_a4.Def_row23_rh_supp_RHLowSlabEleventhCell02
import Definitions.hex_46.hex_2a.Def_row23_rh_supp_RHLowSlabEleventhCell03
import Definitions.hex_64.hex_6b.Def_row23_rh_supp_RHLowSlabEleventhCell04
import Definitions.hex_a5.hex_e0.Def_row23_rh_supp_RHLowSlabEleventhCell05
import Definitions.hex_44.hex_4b.Def_row23_rh_supp_RHLowSlabEleventhCell06
import Definitions.hex_de.hex_95.Def_row23_rh_supp_RHLowSlabEleventhCell07
import Definitions.hex_6c.hex_f5.Def_row23_rh_supp_RHLowSlabEleventhCell08
import Definitions.hex_44.hex_51.Def_row23_rh_supp_RHLowSlabEleventhCell09
import Definitions.hex_3a.hex_42.Def_row23_rh_supp_RHLowSlabEleventhCell10
import Definitions.hex_0d.hex_3e.Def_row23_rh_supp_RHLowSlabEleventhCell11
import Definitions.hex_8e.hex_82.Def_row23_rh_supp_RHLowSlabEleventhCell12
import Definitions.hex_d3.hex_70.Def_row23_rh_supp_RHLowSlabEleventhCell13
import Definitions.hex_0c.hex_06.Def_row23_rh_supp_RHLowSlabEleventhCell14
import Definitions.hex_cc.hex_13.Def_row23_rh_supp_RHLowSlabEleventhCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabEleventhPilot
theorem slab_clear : EdgeClearGlue.SlabClear (211 / 32 : ℝ) (212 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (211 / 32 : ℝ) := by
    change (Q.frac 211 32).val = _
    exact Q.cv_frac 211 32
  have hhi : slab.hi.val = (212 / 32 : ℝ) := by
    change (Q.add (Q.frac 211 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 211 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabEleventhPilot
#print axioms RHLowSlabEleventhPilot.slab_clear


