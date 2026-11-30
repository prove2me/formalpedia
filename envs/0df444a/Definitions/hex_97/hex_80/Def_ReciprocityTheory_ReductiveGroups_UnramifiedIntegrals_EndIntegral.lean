-- Prove2me | Definitions.hex_97.hex_80.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_EndIntegral
-- name    : ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_EndIntegral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:40:21.062046+00:00
-- url     : https://prove2.me/theorems/9780ab49-7ec9-428d-9aa1-957cef274d5b
-- title:
--   End Integral
-- statement:
--   Definitions and structural lemmas for End Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/EndIntegral.lean

import Mathlib
import Definitions.hex_c7.hex_28.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnLat
import Definitions.hex_cb.hex_0b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnEndo
import Definitions.hex_58.hex_b1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgTorInt
import Definitions.hex_c8.hex_21.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormSqrtNegPowPrimeSqSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
end ReciprocityTheory.ChartRestriction.L1


