-- Prove2me | solution 2 for PositivityTheory.KB.SimplicialChains.chMap_chMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:14:43.151124+00:00
-- url     : https://prove2.me/submissions/a59a38f8-4bff-4bd1-9b62-070e83e21d5d

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_aa.hex_1e.Thm_PositivityTheory_KB_SimplicialChains_chMap_single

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
variable {X Y Z : Type}
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution (f : X → Y) (g : Y → Z) (n : ℕ) (c : HC X n) :
    chMap g n (chMap f n c) = chMap (g ∘ f) n c := by
  refine eq_of_single (chMap g n ∘ₗ chMap f n) (chMap (g ∘ f) n) (fun t => ?_) c
  simp only [LinearMap.comp_apply, chMap_single]
  rfl
end PositivityTheory.KB.SimplicialChains
