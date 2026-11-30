-- Prove2me | Definitions.hex_75.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_NcBound
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_NcBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T01:19:11.092677+00:00
-- url     : https://prove2.me/theorems/757c22d2-79d4-4905-bcdd-67a3ddf1d939
-- title:
--   Nc Bound
-- statement:
--   Definitions and structural lemmas for Nc Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/AnalyticVectors/NcBound.lean

import Definitions.hex_2d.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_WeightBound
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section Unitary
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
end Unitary
end ReciprocityTheory.ChartRestriction.DS


