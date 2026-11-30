-- Prove2me | solution 1 for RealIntervals.characterize_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:34:55.761284+00:00
-- url     : https://prove2.me/submissions/4b52d54b-2962-4b4f-be36-806edccd468e

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_b4.hex_be.Thm_RealIntervals_bdd_subset_Icc

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} {a : ℝ}
    (h_infX : IsGLB X a) (h_supX : IsLUB X a)
    : (X = {a}) := by
  apply Subset.antisymm
  . apply subset_trans (bdd_subset_Icc h_infX h_supX)
    exact Set.Icc_subset {a} rfl rfl
  . rw [singleton_subset_iff]
    rcases IsLUB.nonempty h_supX with ⟨x, xX⟩
    have : a = x := LE.le.antisymm (h_infX.1 xX) (h_supX.1 xX)
    exact mem_of_eq_of_mem (id this) xX
end RealIntervals
