-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.ibd_ibd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:22.045412+00:00
-- url     : https://prove2.me/submissions/2b9484a5-e891-4ae9-84ae-4ada033c68dd

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_ff.hex_78.Thm_PositivityTheory_KB_SimplicialChains_hbd_hbd
import Theorems.hex_25.hex_be.Thm_PositivityTheory_KB_SimplicialChains_ph_ps
import Theorems.hex_29.hex_68.Thm_PositivityTheory_KB_SimplicialChains_ibd_ph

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
theorem _root_.solution (m : ℕ) (z : HC G (m + 2)) : ibd G m (ibd G (m + 1) z) = 0 := by
  rw [← ph_ps _ z, ibd_ph, ibd_ph, hbd_hbd, map_zero]
end PositivityTheory.KB.SimplicialChains
