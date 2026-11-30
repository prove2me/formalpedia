-- Prove2me | solution 2 for PositivityTheory.KB.SimplicialChains.ph_hD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:03.303645+00:00
-- url     : https://prove2.me/submissions/bf767172-fa8b-43d5-8507-0d022ca9657a

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_f4.hex_19.Thm_PositivityTheory_KB_SimplicialChains_hD_left
import Theorems.hex_88.hex_54.Thm_PositivityTheory_KB_SimplicialChains_ph_chMap_left
import Theorems.hex_94.hex_48.Thm_PositivityTheory_KB_SimplicialChains_ps_ph_single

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
theorem _root_.solution (a : G) (m : ℕ) (c : HC G (m + 1)) : ph (m + 1) (hD a (m + 1) c) = hI a m (ph m c) := by
  refine eq_of_single (ph (m + 1) ∘ₗ hD a (m + 1)) (hI a m ∘ₗ ph m) (fun x => ?_) c
  simp only [LinearMap.comp_apply, hI]
  rw [ps_ph_single, hD_left, ph_chMap_left]
end PositivityTheory.KB.SimplicialChains
