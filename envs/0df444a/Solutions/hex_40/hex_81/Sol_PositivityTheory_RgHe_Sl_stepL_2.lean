-- Prove2me | solution 2 for PositivityTheory.RgHe.Sl.stepL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:07.545642+00:00
-- url     : https://prove2.me/submissions/fa13c0d7-2017-4422-90d7-5ff3bace43f3

import Definitions.hex_f5.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_IntertwinerAdjoints_IntertwAdj
import Definitions.hex_6a.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_IntertwinerAdjoints_Imports
import Theorems.hex_d2.hex_d7.Thm_PositivityTheory_RgHe_Sl_stepL_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Sl
namespace PositivityTheory.RgHe.Sl
theorem _root_.solution : PositivityTheory.RgHe.Models → PositivityTheory.RgHe.OfInt → PositivityTheory.RgHe.Seed → PositivityTheory.RgHe.DecEx2 → PositivityTheory.RgHe.StepL :=
  stepL_of
end PositivityTheory.RgHe.Sl
