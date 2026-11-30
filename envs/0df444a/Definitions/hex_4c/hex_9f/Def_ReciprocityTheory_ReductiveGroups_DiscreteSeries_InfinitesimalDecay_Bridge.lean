-- Prove2me | Definitions.hex_4c.hex_9f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_Bridge
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_Bridge
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T14:29:31.380077+00:00
-- url     : https://prove2.me/theorems/4c9ff3bf-e9f2-550e-9817-aa7bc8ea396c
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/Bridge.lean

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_7a.hex_53.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroTopA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end ReciprocityTheory.ChartRestriction.DS.DecInf


