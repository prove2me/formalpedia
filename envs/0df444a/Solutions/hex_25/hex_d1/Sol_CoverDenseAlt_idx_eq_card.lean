-- Prove2me | solution 1 for CoverDenseAlt.idx_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:43:18.944701+00:00
-- url     : https://prove2.me/submissions/d4a0cd46-fe49-466d-bcdc-3c703e2dcfd1

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
namespace CoverDenseAlt
theorem _root_.solution (N F : Submodule R M) : idx N F = Nat.card (F ⧸ N.comap F.subtype) := rfl
end CoverDenseAlt
