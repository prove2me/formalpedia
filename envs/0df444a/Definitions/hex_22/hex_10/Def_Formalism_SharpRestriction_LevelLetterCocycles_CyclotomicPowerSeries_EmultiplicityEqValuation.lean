-- Prove2me | Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:11:12.433209+00:00
-- url     : https://prove2.me/theorems/22106e00-ab3c-4650-a484-d47c672ae0a7
-- title:
--   Emultiplicity Eq Valuation
-- statement:
--   Definitions and structural lemmas for Emultiplicity Eq Valuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type*} [Field LL] [CharZero LL]
end LevelStatements.Ln03


