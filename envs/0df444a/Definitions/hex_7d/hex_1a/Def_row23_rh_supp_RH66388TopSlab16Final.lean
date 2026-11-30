-- Prove2me | Definitions.hex_7d.hex_1a.Def_row23_rh_supp_RH66388TopSlab16Final
-- name    : row23_rh_supp_RH66388TopSlab16Final
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T23:13:18.37648+00:00
-- url     : https://prove2.me/theorems/7d1a0fe5-3771-4af4-bc50-9b791a3f8a4b
-- title:
--   Row 23 RH support: RH66388TopSlab16Final
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Theorems.hex_a5.hex_39.Thm_Arb4_slabOK_sound
import Theorems.hex_f6.hex_0f.Thm_Arb4_Q_cv_nat
import Theorems.hex_3d.hex_ad.Thm_Arb4_Q_cv_frac
import Theorems.hex_c5.hex_a9.Thm_Arb4_Q_cv_add
import Definitions.hex_59.hex_42.Def_row23_rh_supp_RH66388Slab16Cell00
import Definitions.hex_18.hex_9e.Def_row23_rh_supp_RH66388Slab16Cell01
import Definitions.hex_3b.hex_18.Def_row23_rh_supp_RH66388Slab16Cell02
import Definitions.hex_74.hex_9f.Def_row23_rh_supp_RH66388Slab16Cell03
import Definitions.hex_81.hex_1f.Def_row23_rh_supp_RH66388Slab16Cell04
import Definitions.hex_03.hex_1c.Def_row23_rh_supp_RH66388Slab16Cell05
import Definitions.hex_86.hex_36.Def_row23_rh_supp_RH66388Slab16Cell06
import Definitions.hex_8a.hex_01.Def_row23_rh_supp_RH66388Slab16Cell07
import Definitions.hex_3d.hex_22.Def_row23_rh_supp_RH66388Slab16Cell08
import Definitions.hex_ae.hex_b7.Def_row23_rh_supp_RH66388Slab16Cell09
import Definitions.hex_3e.hex_56.Def_row23_rh_supp_RH66388Slab16Cell10
import Definitions.hex_81.hex_6f.Def_row23_rh_supp_RH66388Slab16Cell11
import Definitions.hex_7a.hex_73.Def_row23_rh_supp_RH66388Slab16Cell12
import Definitions.hex_2b.hex_33.Def_row23_rh_supp_RH66388Slab16Cell13
import Definitions.hex_c7.hex_62.Def_row23_rh_supp_RH66388Slab16Cell14
import Definitions.hex_98.hex_15.Def_row23_rh_supp_RH66388Slab16Cell15
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open Arb4 Arb4.Q
namespace RH66388TopSlab16R016

/-- A zero-free slab begins at the upper edge of the new band. -/
theorem top_slab_clear :
    EdgeClearGlue.SlabClear (66388 : ℝ) ((66388 : ℝ) + 25 / 8192) := by
  have hcells : ∀ j, j < slab.m → Arb4.cellOK slab j = true := by
    intro j hj
    have hm : slab.m = 16 := rfl
    rw [hm] at hj
    interval_cases j
    · exact cell00_checked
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
    exact ⟨head_checked, hcells⟩
  have h := Arb4.slabOK_sound slab hok
  have hlo : slab.lo.val = (66388 : ℝ) := by
    change (Q.ofNat 66388).val = (66388 : ℝ)
    exact Q.cv_nat 66388
  have hhi : slab.hi.val = (66388 : ℝ) + 25 / 8192 := by
    change (Q.add (Q.ofNat 66388) (Q.frac 25 8192)).val = _
    exact Q.cv_add _ _ _ _ (Q.cv_nat 66388) (Q.cv_frac 25 8192)
  rw [hlo, hhi] at h
  exact h

end RH66388TopSlab16R016
#print axioms RH66388TopSlab16R016.top_slab_clear


