-- Prove2me | Definitions.hex_51.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdSubLtEqFactorial
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdSubLtEqFactorial
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:11:54.278046+00:00
-- url     : https://prove2.me/theorems/51dd6aeb-ae1a-4f18-9e37-1b8c20a4aa7a
-- title:
--   Prod Sub Lt Eq Factorial
-- statement:
--   Definitions and structural lemmas for Prod Sub Lt Eq Factorial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ProdSubLtEqFactorial.lean

import Definitions.hex_8e.hex_de.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdDefs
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


