-- Prove2me | Definitions.hex_52.hex_3e.Def_row23_rh_supp_RHLowSlabFifthFinal
-- name    : row23_rh_supp_RHLowSlabFifthFinal
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:29:49.669379+00:00
-- url     : https://prove2.me/theorems/523e8a21-06e6-4928-97e4-3dbbfc78a10d
-- title:
--   Row 23 RH support: RHLowSlabFifthFinal
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_59.hex_86.Def_row23_rh_supp_RHLowSlabFifthPilot
import Definitions.hex_7d.hex_4c.Def_row23_rh_supp_RHLowSlabFifthCell01
import Definitions.hex_77.hex_d9.Def_row23_rh_supp_RHLowSlabFifthCell02
import Definitions.hex_4a.hex_48.Def_row23_rh_supp_RHLowSlabFifthCell03
import Definitions.hex_fa.hex_80.Def_row23_rh_supp_RHLowSlabFifthCell04
import Definitions.hex_02.hex_f3.Def_row23_rh_supp_RHLowSlabFifthCell05
import Definitions.hex_fd.hex_f2.Def_row23_rh_supp_RHLowSlabFifthCell06
import Definitions.hex_95.hex_6e.Def_row23_rh_supp_RHLowSlabFifthCell07
import Definitions.hex_5f.hex_e4.Def_row23_rh_supp_RHLowSlabFifthCell08
import Definitions.hex_38.hex_13.Def_row23_rh_supp_RHLowSlabFifthCell09
import Definitions.hex_28.hex_89.Def_row23_rh_supp_RHLowSlabFifthCell10
import Definitions.hex_d2.hex_93.Def_row23_rh_supp_RHLowSlabFifthCell11
import Definitions.hex_b9.hex_75.Def_row23_rh_supp_RHLowSlabFifthCell12
import Definitions.hex_2e.hex_32.Def_row23_rh_supp_RHLowSlabFifthCell13
import Definitions.hex_b2.hex_93.Def_row23_rh_supp_RHLowSlabFifthCell14
import Definitions.hex_a9.hex_5a.Def_row23_rh_supp_RHLowSlabFifthCell15
import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RHLowSlabFifthPilot
theorem slab_clear : EdgeClearGlue.SlabClear (205 / 32 : ℝ) (103 / 16 : ℝ) := by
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
  have hlo : slab.lo.val = (205 / 32 : ℝ) := by
    change (Q.frac 205 32).val = _
    exact Q.cv_frac 205 32
  have hhi : slab.hi.val = (103 / 16 : ℝ) := by
    change (Q.add (Q.frac 205 32) (Q.frac 1 32)).val = _
    have hone : (Q.frac 1 32).val = (1 / 32 : ℝ) := by
      norm_num [Q.val, Q.frac]
    rw [Q.cv_add _ _ _ _ (Q.cv_frac 205 32) hone]
    norm_num
  rw [hlo, hhi] at h
  exact h
end RHLowSlabFifthPilot
#print axioms RHLowSlabFifthPilot.slab_clear


