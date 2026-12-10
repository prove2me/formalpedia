-- Prove2me | Definitions.hex_4e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfCoeffNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfCoeffNeZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T10:03:32.452368+00:00
-- url     : https://prove2.me/theorems/4e0b263c-d049-53f5-b46f-a6284507eb42
-- title:
--   Mem Of Coeff Ne Zero
-- statement:
--   Definitions and structural lemmas for Mem Of Coeff Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemOfCoeffNeZero.lean

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Toroidal GlobalTheory.LocM
namespace GlobalTheory.PolFan
namespace ConeMeet
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m m' : ℕ}
end ConeMeet
end GlobalTheory.PolFan


