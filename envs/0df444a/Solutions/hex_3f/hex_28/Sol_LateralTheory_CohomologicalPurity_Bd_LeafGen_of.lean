-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.LeafGen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:02:54.95095+00:00
-- url     : https://prove2.me/submissions/c0f3d73d-6db0-4fc5-8056-ea6f3d23fd34

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_74.hex_2b.Def_Development_EtaleCohomology_CohomologicalPurity_FreePMapMk
import Theorems.hex_fa.hex_af.Thm_LateralTheory_CohomologicalPurity_Bd_GenPf_part1
import Theorems.hex_1e.hex_5f.Thm_LateralTheory_CohomologicalPurity_Bd_GenPf_part2
import Theorems.hex_2e.hex_c5.Thm_LateralTheory_CohomologicalPurity_Bd_GenPf_part3
import Theorems.hex_26.hex_b0.Thm_LateralTheory_CohomologicalPurity_Bd_GenPf_part4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
namespace LateralTheory.CohomologicalPurity.Bd
theorem _root_.solution : LeafGen := by
  intro R _ P
  exact ⟨fun g x => GenPf.part1 R P g x, fun P' f U x => GenPf.part2 R P P' f U x,
    fun G φ ψ h => GenPf.part3 R P G φ ψ h, fun G t ht => GenPf.part4 R P G t ht⟩
end LateralTheory.CohomologicalPurity.Bd
