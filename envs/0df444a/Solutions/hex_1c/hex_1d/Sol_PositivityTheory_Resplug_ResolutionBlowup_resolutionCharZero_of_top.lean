-- Prove2me | solution 1 for PositivityTheory.Resplug.ResolutionBlowup.resolutionCharZero_of_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:02:47.880578+00:00
-- url     : https://prove2.me/submissions/3591688c-d912-45bd-bd8a-767839d19831

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_c6.hex_3e.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ConclusionOfSmooth_c238b0bfbadc9a67
import Definitions.hex_54.hex_de.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_ResolutionCharZeroOfTop
import Theorems.hex_40.hex_3e.Thm_PositivityTheory_Resplug_ResolutionBlowup_isBlowupSeq_topMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
open PositivityTheory PositivityTheory.Resplug PositivityTheory.Resplug.ResolutionBlowup
namespace PositivityTheory.Resplug.ResolutionBlowup
theorem _root_.solution (h : TopRes) : GlobalTheory.CompanionTheory.Hypotheses₂.ResolutionCharZero := by
  obtain ⟨R, hR, -, -⟩ := h
  intro k _ _ X g _ hqc _ hred
  have := hqc
  have := hred
  obtain ⟨h1, -, h3, -, -, h6⟩ := hR k X g
  exact ⟨_, (R k X g).topMap, isBlowupSeq_topMap _, h1, h3, h6⟩
end PositivityTheory.Resplug.ResolutionBlowup
