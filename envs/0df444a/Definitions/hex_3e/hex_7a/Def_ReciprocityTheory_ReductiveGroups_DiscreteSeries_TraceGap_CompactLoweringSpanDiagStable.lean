-- Prove2me | Definitions.hex_3e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CompactLoweringSpanDiagStable
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CompactLoweringSpanDiagStable
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:44:29.677558+00:00
-- url     : https://prove2.me/theorems/3e7aa27d-975f-569e-a29c-4961bc471aa7
-- title:
--   Compact Lowering Span Diag Stable
-- statement:
--   Definitions and structural lemmas for Compact Lowering Span Diag Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/CompactLoweringSpanDiagStable.lean

import Definitions.hex_39.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCoreA
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
section Straight
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
end Straight
end ReciprocityTheory.ChartRestriction.DS.TRGap


