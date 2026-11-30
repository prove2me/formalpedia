-- Prove2me | Definitions.hex_9f.hex_3f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_IsClosedUWset
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_IsClosedUWset
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:14:26.135091+00:00
-- url     : https://prove2.me/theorems/9f3fa17a-2022-4319-97a6-787bc8a729a4
-- title:
--   Is Closed UWset
-- statement:
--   Definitions and structural lemmas for Is Closed UWset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/BesselVectors/IsClosedUWset.lean

import Definitions.hex_a7.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_SIntShiftEqSmul
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TopPi
open ReciprocityTheory.ChartRestriction.DS.Lap
variable {k r : ℕ}
end ReciprocityTheory.ChartRestriction.DS.Lap.TopPi


