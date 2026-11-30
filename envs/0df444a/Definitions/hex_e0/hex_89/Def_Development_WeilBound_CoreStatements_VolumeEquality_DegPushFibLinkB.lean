-- Prove2me | Definitions.hex_e0.hex_89.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkB
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkB
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:18:15.65832+00:00
-- url     : https://prove2.me/theorems/e089eaf5-d1ec-5fb0-981c-e079cc631fd3
-- title:
--   Deg Push Fib Link B
-- statement:
--   Definitions and structural lemmas for Deg Push Fib Link B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkB.lean

import Definitions.hex_e4.hex_8c.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open GlobalTheory.CompanionTheory.Ar Matrix
variable {Ω₀ Ω Ω₃ V : Type} [Field Ω₀] [Field Ω] [Field Ω₃] [AddCommGroup V] [Module Ω V] {r : ℕ}
end SheetDecomposition


