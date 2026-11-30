-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.hbd_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:38.453283+00:00
-- url     : https://prove2.me/submissions/7ba5bd0d-3f53-4b7b-8292-af78d9e9243d

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc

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
theorem _root_.solution (n : ℕ) (t : Fin (n + 1) → X) :
    hbd X n (Finsupp.single t 1) =
      ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) • Finsupp.single (t ∘ j.succAbove) (1 : ℝ) := by
  rw [hbd, Finsupp.linearCombination_single, one_smul]
end PositivityTheory.KB.SimplicialChains
