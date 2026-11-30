-- Prove2me | Definitions.hex_b6.hex_57.Def_row23_rh_supp_RHLowSlabThirdFinal
-- name    : row23_rh_supp_RHLowSlabThirdFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:17:49.901803+00:00
-- url     : https://prove2.me/theorems/b6570504-7497-4895-937d-9553abdca11b
-- title:
--   Row 23 RH support: RHLowSlabThirdFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_69.hex_b7.Def_row23_rh_supp_RHLowSlabThirdPilot
import Definitions.hex_83.hex_62.Def_row23_rh_supp_RHLowSlabThirdCell01
import Definitions.hex_43.hex_be.Def_row23_rh_supp_RHLowSlabThirdCell02
import Definitions.hex_6b.hex_dd.Def_row23_rh_supp_RHLowSlabThirdCell03
import Definitions.hex_20.hex_96.Def_row23_rh_supp_RHLowSlabThirdCell04
import Definitions.hex_03.hex_df.Def_row23_rh_supp_RHLowSlabThirdCell05
import Definitions.hex_7a.hex_19.Def_row23_rh_supp_RHLowSlabThirdCell06
import Definitions.hex_33.hex_f6.Def_row23_rh_supp_RHLowSlabThirdCell07
import Definitions.hex_c5.hex_db.Def_row23_rh_supp_RHLowSlabThirdCell08
import Definitions.hex_73.hex_50.Def_row23_rh_supp_RHLowSlabThirdCell09
import Definitions.hex_0a.hex_4c.Def_row23_rh_supp_RHLowSlabThirdCell10
import Definitions.hex_96.hex_19.Def_row23_rh_supp_RHLowSlabThirdCell11
import Definitions.hex_c2.hex_7d.Def_row23_rh_supp_RHLowSlabThirdCell12
import Definitions.hex_62.hex_b2.Def_row23_rh_supp_RHLowSlabThirdCell13
import Definitions.hex_50.hex_f7.Def_row23_rh_supp_RHLowSlabThirdCell14
import Definitions.hex_92.hex_cc.Def_row23_rh_supp_RHLowSlabThirdCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabThirdPilot
theorem slab_clear : EdgeClearGlue.SlabClear (203 / 32 : ℝ) (51 / 8 : ℝ) := by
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
  have hlo : slab.lo.val = (203 / 32 : ℝ) := by
    change (Q.frac 203 32).val = _
    exact Q.cv_frac 203 32
  have hhi : slab.hi.val = (51 / 8 : ℝ) := by
    change (Q.add (Q.frac 203 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 203 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabThirdPilot
#print axioms RHLowSlabThirdPilot.slab_clear


