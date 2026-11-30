-- Prove2me | Definitions.hex_45.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ThmFD
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ThmFD
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T17:08:43.486273+00:00
-- url     : https://prove2.me/theorems/45602249-3b2d-56d6-9957-cc7b0e863d39
-- title:
--   Thm FD
-- statement:
--   Definitions and structural lemmas for Thm FD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ThmFD.lean

import Definitions.hex_a1.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdStep
import Definitions.hex_71.hex_8f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdUpper
import Definitions.hex_8b.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumNormAdjointSqEqHsOp
import Definitions.hex_fe.hex_01.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdLower
import Definitions.hex_0b.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdPointwise
import Definitions.hex_cd.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdConst
import Definitions.hex_0f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntegrableOfContinuousCompact
import Definitions.hex_3b.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Sandwich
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


