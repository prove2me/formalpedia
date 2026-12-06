-- Prove2me | Definitions.hex_ce.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfPosDef
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfPosDef
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T20:55:16.597485+00:00
-- url     : https://prove2.me/theorems/cecb32a8-cdf7-5f3b-a705-9a33f7910294
-- title:
--   Det Ne Of Pos Def
-- statement:
--   Definitions and structural lemmas for Det Ne Of Pos Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DetNeOfPosDef.lean

import Definitions.hex_75.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SmulOneConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.Glob
namespace DSiegH
variable {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℂ}
end DSiegH
end PositivityTheory.Rg.Sw.Glob


