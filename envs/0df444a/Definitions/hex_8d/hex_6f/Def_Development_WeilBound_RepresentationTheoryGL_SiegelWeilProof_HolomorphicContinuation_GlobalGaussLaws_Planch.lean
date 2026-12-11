-- Prove2me | Definitions.hex_8d.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Planch
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Planch
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:30:26.727879+00:00
-- url     : https://prove2.me/theorems/8d6f3413-d557-561b-80bc-50e7549d5d62
-- title:
--   Planch
-- statement:
--   Definitions and structural lemmas for Planch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/Planch.lean

import Definitions.hex_b0.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ReTraceEq
import Definitions.hex_cf.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlanchLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory FourierTransform
namespace PositivityTheory.Rg.Sw.Glob.PlanchH
open PositivityTheory.Rg.Sw.Glob.FTD
variable {m n : ℕ}
end PositivityTheory.Rg.Sw.Glob.PlanchH
namespace PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.FTD PositivityTheory.Rg.Sw.Glob.PlanchH
end PositivityTheory.Rg.Sw.Glob


