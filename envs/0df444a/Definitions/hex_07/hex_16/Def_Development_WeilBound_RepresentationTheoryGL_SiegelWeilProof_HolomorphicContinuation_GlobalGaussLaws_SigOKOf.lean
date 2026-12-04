-- Prove2me | Definitions.hex_07.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SigOKOf
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SigOKOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:58:09.960571+00:00
-- url     : https://prove2.me/theorems/07160dd9-3263-594a-8cd1-914308f137f3
-- title:
--   Sig OKOf
-- statement:
--   Definitions and structural lemmas for Sig OKOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SigOKOf.lean

import Definitions.hex_32.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SigAtLeast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.Rg.Sw.Glob
end PositivityTheory.Rg.Sw.Glob


