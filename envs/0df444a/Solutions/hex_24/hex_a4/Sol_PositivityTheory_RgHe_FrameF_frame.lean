-- Prove2me | solution 1 for PositivityTheory.RgHe.FrameF.frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T19:06:48.058471+00:00
-- url     : https://prove2.me/submissions/87815954-c7ad-4404-bb6b-03690f599cbd

import Definitions.hex_e0.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_Assembly
import Definitions.hex_b3.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_Imports
import Theorems.hex_c1.hex_81.Thm_PositivityTheory_RgHe_FrameA_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.FrameF
namespace PositivityTheory.RgHe.FrameF
theorem _root_.solution : PositivityTheory.RgHe.Frame := PositivityTheory.RgHe.FrameA.frame
end PositivityTheory.RgHe.FrameF
