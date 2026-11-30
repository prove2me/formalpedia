-- Prove2me | Definitions.hex_68.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndep
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:42:32.532993+00:00
-- url     : https://prove2.me/theorems/68d45398-f757-5931-b54d-b51d2c3447d8
-- title:
--   Cayley Indep
-- statement:
--   Definitions and structural lemmas for Cayley Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/CayleyIndep.lean

import Definitions.hex_57.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NonvanishingHypotheses
import Definitions.hex_52.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndepA
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CayleyIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open Matrix
end ReciprocityTheory.ChartRestriction.DS.Lap


