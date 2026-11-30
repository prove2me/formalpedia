-- Prove2me | Definitions.hex_c0.hex_1d.Def_row23_rh_supp_RHLowSlabNinthFinal
-- name    : row23_rh_supp_RHLowSlabNinthFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:43:15.406231+00:00
-- url     : https://prove2.me/theorems/c01d97ce-bc87-4788-acad-2f362cf52845
-- title:
--   Row 23 RH support: RHLowSlabNinthFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_ec.hex_ec.Def_row23_rh_supp_RHLowSlabNinthPilot
import Definitions.hex_e4.hex_89.Def_row23_rh_supp_RHLowSlabNinthCell01
import Definitions.hex_24.hex_8b.Def_row23_rh_supp_RHLowSlabNinthCell02
import Definitions.hex_a6.hex_09.Def_row23_rh_supp_RHLowSlabNinthCell03
import Definitions.hex_af.hex_8a.Def_row23_rh_supp_RHLowSlabNinthCell04
import Definitions.hex_3c.hex_5a.Def_row23_rh_supp_RHLowSlabNinthCell05
import Definitions.hex_5e.hex_57.Def_row23_rh_supp_RHLowSlabNinthCell06
import Definitions.hex_36.hex_15.Def_row23_rh_supp_RHLowSlabNinthCell07
import Definitions.hex_70.hex_9f.Def_row23_rh_supp_RHLowSlabNinthCell08
import Definitions.hex_af.hex_9f.Def_row23_rh_supp_RHLowSlabNinthCell09
import Definitions.hex_eb.hex_78.Def_row23_rh_supp_RHLowSlabNinthCell10
import Definitions.hex_30.hex_d8.Def_row23_rh_supp_RHLowSlabNinthCell11
import Definitions.hex_26.hex_d0.Def_row23_rh_supp_RHLowSlabNinthCell12
import Definitions.hex_ae.hex_13.Def_row23_rh_supp_RHLowSlabNinthCell13
import Definitions.hex_17.hex_c2.Def_row23_rh_supp_RHLowSlabNinthCell14
import Definitions.hex_12.hex_6a.Def_row23_rh_supp_RHLowSlabNinthCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabNinthPilot
theorem slab_clear : EdgeClearGlue.SlabClear (209 / 32 : ℝ) (210 / 32 : ℝ) := by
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
  have hlo : slab.lo.val = (209 / 32 : ℝ) := by
    change (Q.frac 209 32).val = _
    exact Q.cv_frac 209 32
  have hhi : slab.hi.val = (210 / 32 : ℝ) := by
    change (Q.add (Q.frac 209 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 209 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabNinthPilot
#print axioms RHLowSlabNinthPilot.slab_clear


