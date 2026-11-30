-- Prove2me | Definitions.hex_aa.hex_db.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUMeasurableSetTriPos
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUMeasurableSetTriPos
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:04:06.453143+00:00
-- url     : https://prove2.me/theorems/aadbfe7a-a4f6-5e08-9cf4-1c739eb260b7
-- title:
--   Vol UMeasurable Set Tri Pos
-- statement:
--   Definitions and structural lemmas for Vol UMeasurable Set Tri Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/VolUMeasurableSetTriPos.lean

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_39.hex_56.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LocalA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
def volUOne (N : ℕ) : TriCo N := (fun _ => 1, 0)
end ReciprocityTheory.ChartRestriction.DS


