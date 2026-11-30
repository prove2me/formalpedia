-- Prove2me | Definitions.hex_58.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfEMkAeval
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfEMkAeval
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:26:05.872539+00:00
-- url     : https://prove2.me/theorems/58df18b5-42e9-5c55-a801-e3de30be56ac
-- title:
--   U2ring Pf EMk Aeval
-- statement:
--   Definitions and structural lemmas for U2ring Pf EMk Aeval, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U2ringPfEMkAeval.lean

import Mathlib
import Definitions.hex_10.hex_3d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfDMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Ln34
section U2E
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
local notation "mkI" y => Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia y)
end U2E
end Formalism.MainNotions.N.Ln34


