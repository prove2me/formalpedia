-- Prove2me | Definitions.hex_6d.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConvEqSum
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ConvEqSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:57:31.705811+00:00
-- url     : https://prove2.me/theorems/6d365eb3-efe1-45a3-bc31-d1a39a3651a8
-- title:
--   Conv Eq Sum
-- statement:
--   Definitions and structural lemmas for Conv Eq Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConvEqSum.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
def conv (g : PowerSeries L) (f : ℤ → M) (k : ℤ) : M := ∑ᶠ j : ℕ, PowerSeries.coeff j g • f (k - j)
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv


