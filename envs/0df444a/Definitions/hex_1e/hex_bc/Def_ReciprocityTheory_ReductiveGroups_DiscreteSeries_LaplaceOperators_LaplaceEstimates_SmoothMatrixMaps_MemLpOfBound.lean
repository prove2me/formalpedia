-- Prove2me | Definitions.hex_1e.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_MemLpOfBound
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_MemLpOfBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T16:18:56.753984+00:00
-- url     : https://prove2.me/theorems/1ebc7aac-11bc-5c7a-8724-018f02001b70
-- title:
--   Mem Lp Of Bound
-- statement:
--   Definitions and structural lemmas for Mem Lp Of Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/MemLpOfBound.lean

import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
import Definitions.hex_8c.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_GapNeed
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Definitions.hex_c0.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrVGA
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
namespace TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
end TDAux
namespace TDAux
end TDAux
end ReciprocityTheory.ChartRestriction.DS.Lap


