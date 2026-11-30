-- Prove2me | Definitions.hex_e6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDlogCoef
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDlogCoef
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:59:30.811577+00:00
-- url     : https://prove2.me/theorems/e68e5ca4-d37e-5294-9241-97f5f8957ed0
-- title:
--   Is Dlog Coef
-- statement:
--   Definitions and structural lemmas for Is Dlog Coef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDlogCoef.lean

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivativeCyclotomicMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
noncomputable section
namespace GlobalTheory.K5.DlogCoef
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
end GlobalTheory.K5.DlogCoef


