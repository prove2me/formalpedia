-- Prove2me | Definitions.hex_1f.hex_bb.Def_row23_rh_supp_RHLowSlabWideFinal
-- name    : row23_rh_supp_RHLowSlabWideFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:07:38.475617+00:00
-- url     : https://prove2.me/theorems/1fbbefc8-2d22-4e7d-be50-5f59e83bd17e
-- title:
--   Row 23 RH support: RHLowSlabWideFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_0b.hex_f7.Def_row23_rh_supp_RHLowSlabWideAboveTwoPiPilot
import Definitions.hex_91.hex_52.Def_row23_rh_supp_RHLowSlabWideCell01
import Definitions.hex_c1.hex_35.Def_row23_rh_supp_RHLowSlabWideCell02
import Definitions.hex_2c.hex_04.Def_row23_rh_supp_RHLowSlabWideCell03
import Definitions.hex_4d.hex_ad.Def_row23_rh_supp_RHLowSlabWideCell04
import Definitions.hex_f8.hex_e8.Def_row23_rh_supp_RHLowSlabWideCell05
import Definitions.hex_07.hex_9f.Def_row23_rh_supp_RHLowSlabWideCell06
import Definitions.hex_3b.hex_fe.Def_row23_rh_supp_RHLowSlabWideCell07
import Definitions.hex_4b.hex_81.Def_row23_rh_supp_RHLowSlabWideCell08
import Definitions.hex_0c.hex_22.Def_row23_rh_supp_RHLowSlabWideCell09
import Definitions.hex_0c.hex_78.Def_row23_rh_supp_RHLowSlabWideCell10
import Definitions.hex_f7.hex_59.Def_row23_rh_supp_RHLowSlabWideCell11
import Definitions.hex_5b.hex_43.Def_row23_rh_supp_RHLowSlabWideCell12
import Definitions.hex_89.hex_54.Def_row23_rh_supp_RHLowSlabWideCell13
import Definitions.hex_1f.hex_5d.Def_row23_rh_supp_RHLowSlabWideCell14
import Definitions.hex_19.hex_f1.Def_row23_rh_supp_RHLowSlabWideCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabWideAboveTwoPiPilot
theorem slab_clear : EdgeClearGlue.SlabClear (201 / 32 : ℝ) (101 / 16 : ℝ) := by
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
  have hlo : slab.lo.val = (201 / 32 : ℝ) := by
    change (Q.frac 201 32).val = _
    exact Q.cv_frac 201 32
  have hhi : slab.hi.val = (101 / 16 : ℝ) := by
    change (Q.add (Q.frac 201 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 201 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabWideAboveTwoPiPilot
#print axioms RHLowSlabWideAboveTwoPiPilot.slab_clear


