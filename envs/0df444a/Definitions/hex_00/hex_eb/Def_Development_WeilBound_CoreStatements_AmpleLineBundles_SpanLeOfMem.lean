-- Prove2me | Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
-- name    : Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:31:08.073748+00:00
-- url     : https://prove2.me/theorems/00ebf2c4-9a88-529a-8f9d-a9f1d58adc77
-- title:
--   Span Le Of Mem
-- statement:
--   Definitions and structural lemmas for Span Le Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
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
namespace CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
section Idx
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
noncomputable def idx (N F : Submodule R M) : ℕ := N.toAddSubgroup.relIndex F.toAddSubgroup
end Idx
end CoverDenseAlt


