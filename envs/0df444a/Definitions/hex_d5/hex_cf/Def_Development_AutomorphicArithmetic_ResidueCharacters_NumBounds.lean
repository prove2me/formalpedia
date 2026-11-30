-- Prove2me | Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
-- name    : Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T18:12:08.826681+00:00
-- url     : https://prove2.me/theorems/d5cfbb48-3420-4974-b90b-25f9cf425f89
-- title:
--   Num Bounds
-- statement:
--   Definitions and structural lemmas for Num Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumBounds.lean

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions
namespace UpperTheory.N.Num
noncomputable def lam (l s : ℕ) (h : ℝ) : ℝ := (s : ℝ) + Real.logb l (2 * h) + 1
variable {l s : ℕ} {h : ℝ}
end UpperTheory.N.Num


