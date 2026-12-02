-- Prove2me | Definitions.hex_f5.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2Proved
-- name    : Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2Proved
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T12:14:27.510077+00:00
-- url     : https://prove2.me/theorems/f59175bb-14d4-5af6-92f3-fdbdee1305a4
-- title:
--   Gram Window2 Proved
-- statement:
--   Definitions and structural lemmas for Gram Window2 Proved, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/GramWindow2Proved.lean

import Definitions.hex_38.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset
section Point
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type}
end Point
end Formalism.MainNotions.G.GramWindowAlt
end


