-- Prove2me | Definitions.hex_32.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLen
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLen
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:51:09.36104+00:00
-- url     : https://prove2.me/theorems/32a7e6c2-d050-43fd-9e3c-d0f64c46215a
-- title:
--   Base Len
-- statement:
--   Definitions and structural lemmas for Base Len, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLen.lean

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
namespace Formalism.MainNotions.N
section Len
variable {O : Type} [CommRing O]
end Len
section Quot
variable {O LL V : Type} [CommRing O] [Field LL] [Algebra O LL] [AddCommGroup V] [Module LL V] [Module O V]
  [IsScalarTower O LL V]
end Quot
end Formalism.MainNotions.N


