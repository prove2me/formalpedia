-- Prove2me | Definitions.hex_7d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProjectionToLevi
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProjectionToLevi
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:29:05.920869+00:00
-- url     : https://prove2.me/theorems/7d2eae37-4bf8-54db-afb6-f781b90e2ec6
-- title:
--   Parabolic Projection To Levi
-- statement:
--   Definitions and structural lemmas for Parabolic Projection To Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicProjectionToLevi.lean

import Mathlib
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open scoped InnerProductSpace
namespace GlobalTheory.LeviProj
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}
end GlobalTheory.LeviProj


