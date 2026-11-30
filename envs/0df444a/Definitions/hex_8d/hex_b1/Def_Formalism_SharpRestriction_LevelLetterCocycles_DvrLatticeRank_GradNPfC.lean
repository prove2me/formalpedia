-- Prove2me | Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:49:08.059382+00:00
-- url     : https://prove2.me/theorems/8db196b0-f0b8-5f27-9a06-d36516bcec45
-- title:
--   Grad NPf C
-- statement:
--   Definitions and structural lemmas for Grad NPf C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfC.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions.N.Ln34
open Finset
section GradNPfVal
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
end GradNPfVal
end Formalism.MainNotions.N.Ln34


