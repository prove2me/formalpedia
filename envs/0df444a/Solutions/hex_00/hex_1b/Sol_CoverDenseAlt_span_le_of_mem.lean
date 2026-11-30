-- Prove2me | solution 1 for CoverDenseAlt.span_le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:25.459895+00:00
-- url     : https://prove2.me/submissions/6e3555fe-4f2e-4c9a-8568-f2f8f5361a5a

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
namespace CoverDenseAlt
theorem _root_.solution {R M ι : Type} [Ring R] [AddCommGroup M] [Module R M] {s : ι → M}
    {F : Submodule R M} (h : ∀ i, s i ∈ F) : Submodule.span R (Set.range s) ≤ F :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
end CoverDenseAlt
