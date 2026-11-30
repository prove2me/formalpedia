-- Prove2me | solution 1 for GlobalTheory.T.compact_exhaustion_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:29:31.928181+00:00
-- url     : https://prove2.me/submissions/0d50a5be-bc1e-41a0-a542-9b6199b6cddd

import Mathlib
import Definitions.hex_52.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactExhaustionStatement
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_e7.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactExhaustionStatementStatement
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_CompanionTheory_WordFam_exhaust


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgDs.K.Exhaust := by
  first | exact @GlobalTheory.CompanionTheory.WordFam.exhaust | exact GlobalTheory.CompanionTheory.WordFam.exhaust | (intros; apply GlobalTheory.CompanionTheory.WordFam.exhaust <;> assumption)
end _root_.GlobalTheory.T
