-- Prove2me | Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T17:11:04.558756+00:00
-- url     : https://prove2.me/theorems/def29e80-9e5d-501e-ab65-6256c305428f
-- title:
--   Fd Cons
-- statement:
--   Definitions and structural lemmas for Fd Cons, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdCons.lean

import Definitions.hex_45.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ThmFD
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer
import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
import Definitions.hex_9d.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdConsA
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


