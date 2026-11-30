-- Prove2me | Definitions.hex_cf.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_HaarMap
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_HaarMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:44:35.409521+00:00
-- url     : https://prove2.me/theorems/cf813e3f-1c25-4356-b24d-a5100b76c479
-- title:
--   Haar Map
-- statement:
--   Definitions and structural lemmas for Haar Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/HaarMap.lean

import Definitions.hex_84.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ClosedSubgroupsStatement
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal NNReal
namespace ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
namespace ConjugationHaarMap
variable {k r : ℕ}
end ConjugationHaarMap
end ReciprocityTheory.ChartRestriction.DS.Lap


