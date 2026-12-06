-- Prove2me | Definitions.hex_b1.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_InV
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_InV
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:59:57.965484+00:00
-- url     : https://prove2.me/theorems/b1389075-f6ae-5f95-9159-a5a755998ec0
-- title:
--   In V
-- statement:
--   Definitions and structural lemmas for In V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/InV.lean

import Definitions.hex_ad.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.V.Pa.B2
variable {l : ℕ} [Fact l.Prime] {L : Loc} (G : Glob l L)
def inV (v : L.Vl) : (plOf G).ι := Sum.inl v
def inU (u : L.St) : (plOf G).ι := Sum.inr u
end UpperTheory.V.Pa.B2


