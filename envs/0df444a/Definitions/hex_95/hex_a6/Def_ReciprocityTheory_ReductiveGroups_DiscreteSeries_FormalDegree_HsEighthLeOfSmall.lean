-- Prove2me | Definitions.hex_95.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HsEighthLeOfSmall
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HsEighthLeOfSmall
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:46:21.010055+00:00
-- url     : https://prove2.me/theorems/95a6e4fd-d791-4582-a1e6-dbd96f95109e
-- title:
--   Hs Eighth Le Of Small
-- statement:
--   Definitions and structural lemmas for Hs Eighth Le Of Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HsEighthLeOfSmall.lean

import Definitions.hex_24.hex_af.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SCoefGeTwoOfHc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
end ReciprocityTheory.ChartRestriction.DS


