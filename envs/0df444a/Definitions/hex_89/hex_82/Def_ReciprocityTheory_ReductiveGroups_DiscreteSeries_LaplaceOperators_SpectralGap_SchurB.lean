-- Prove2me | Definitions.hex_89.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_SchurB
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_SchurB
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:25:41.368161+00:00
-- url     : https://prove2.me/theorems/8982faef-1f97-47ec-bde3-0bf5e8f82a94
-- title:
--   Schur B
-- statement:
--   Definitions and structural lemmas for Schur B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/SchurB.lean

import Definitions.hex_20.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_Groups
import Definitions.hex_8b.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_HaarUniq
import Definitions.hex_cf.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_HaarMap
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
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
open scoped InnerProductSpace ENNReal NNReal
namespace ReciprocityTheory.ChartRestriction.DS.Lap
namespace SchurBAux
open Formalism.QuantumDeterminants
end SchurBAux
open Formalism.QuantumDeterminants SchurBAux
end ReciprocityTheory.ChartRestriction.DS.Lap


