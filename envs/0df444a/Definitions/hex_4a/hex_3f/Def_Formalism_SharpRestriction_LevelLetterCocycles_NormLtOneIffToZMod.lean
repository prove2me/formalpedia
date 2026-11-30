-- Prove2me | Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:34:15.573315+00:00
-- url     : https://prove2.me/theorems/4a3f9ab1-27b2-4b76-a212-9b0c4f6ee929
-- title:
--   Norm Lt One Iff To ZMod
-- statement:
--   Definitions and structural lemmas for Norm Lt One Iff To ZMod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NormLtOneIffToZMod.lean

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
namespace Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc
variable {l : ℕ} [hl : Fact l.Prime]
end Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc


