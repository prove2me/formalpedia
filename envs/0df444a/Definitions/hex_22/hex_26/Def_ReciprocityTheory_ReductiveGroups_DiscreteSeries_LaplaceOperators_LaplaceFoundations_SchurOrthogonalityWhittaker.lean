-- Prove2me | Definitions.hex_22.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_SchurOrthogonalityWhittaker
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_SchurOrthogonalityWhittaker
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:26:18.082786+00:00
-- url     : https://prove2.me/theorems/222669cd-a449-5a57-9354-2e2f6aaacf66
-- title:
--   Schur Orthogonality Whittaker
-- statement:
--   Definitions and structural lemmas for Schur Orthogonality Whittaker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/SchurOrthogonalityWhittaker.lean

import Definitions.hex_b1.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_MeasurableEmbeddingLeftMulOfIsUnit
import Definitions.hex_9e.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_LowestKTypeIntertwinerExists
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
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas
open ReciprocityTheory.ChartRestriction.DS Formalism.QuantumDeterminants
variable {k r : ℕ}
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas


