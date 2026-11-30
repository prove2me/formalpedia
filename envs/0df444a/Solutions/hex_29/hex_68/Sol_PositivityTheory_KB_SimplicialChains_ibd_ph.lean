-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.ibd_ph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:05:16.356335+00:00
-- url     : https://prove2.me/submissions/00062475-304c-4c5f-9b9b-34bad7e09083

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_2b.hex_2d.Thm_PositivityTheory_KB_SimplicialChains_hbd_single
import Theorems.hex_27.hex_02.Thm_PositivityTheory_KB_SimplicialChains_ph_single
import Theorems.hex_c5.hex_f1.Thm_PositivityTheory_KB_SimplicialChains_ibd_single
import Theorems.hex_80.hex_4c.Thm_PositivityTheory_KB_SimplicialChains_rat_succAbove_zero
import Theorems.hex_61.hex_0d.Thm_PositivityTheory_KB_SimplicialChains_rat_succAbove_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution (m : ℕ) (c : HC G (m + 2)) : ibd G m (ph (m + 1) c) = ph m (hbd G (m + 1) c) := by
  refine eq_of_single (ibd G m ∘ₗ ph (m + 1)) (ph m ∘ₗ hbd G (m + 1)) (fun x => ?_) c
  simp only [LinearMap.comp_apply, ph_single, ibd_single, hbd_single, map_sum, map_smul]
  conv_rhs => rw [Fin.sum_univ_succ]
  congr 1
  · rw [rat_succAbove_zero]
    simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [rat_succAbove_succ, Fin.val_succ]
end PositivityTheory.KB.SimplicialChains
