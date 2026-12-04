-- Prove2me | Definitions.hex_a0.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZpowMemOfValOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZpowMemOfValOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:04:22.207831+00:00
-- url     : https://prove2.me/theorems/a0ece7d4-2fc2-5f26-b0fa-5a4fdf436b25
-- title:
--   Zpow Mem Of Val One
-- statement:
--   Definitions and structural lemmas for Zpow Mem Of Val One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZpowMemOfValOne.lean

import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DoubleCosetDivisors
open Matrix
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.DoubleCosetDivisors


