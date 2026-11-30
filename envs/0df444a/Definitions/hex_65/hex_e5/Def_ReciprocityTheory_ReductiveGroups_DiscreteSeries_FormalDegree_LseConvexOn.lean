-- Prove2me | Definitions.hex_65.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_LseConvexOn
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_LseConvexOn
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:05:51.063095+00:00
-- url     : https://prove2.me/theorems/65e5b6f3-2a3e-4c1a-a418-125a7d997e86
-- title:
--   Lse Convex On
-- statement:
--   Definitions and structural lemmas for Lse Convex On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LseConvexOn.lean

import Definitions.hex_bf.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_EigenvectorUnitaryMulStar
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
section LSE
variable {ι : Type*} [Fintype ι]
end LSE
end ReciprocityTheory.ChartRestriction.DS


