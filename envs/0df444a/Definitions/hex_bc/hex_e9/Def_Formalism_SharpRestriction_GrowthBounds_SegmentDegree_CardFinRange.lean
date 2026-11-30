-- Prove2me | Definitions.hex_bc.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CardFinRange
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CardFinRange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:07:55.810987+00:00
-- url     : https://prove2.me/theorems/bce98294-9958-435e-81c4-0eaccf23ef08
-- title:
--   Card Fin Range
-- statement:
--   Definitions and structural lemmas for Card Fin Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CardFinRange.lean

import Definitions.hex_3b.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfParts
import Definitions.hex_fd.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ReflectionMemGlevCastSucc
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
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section Dict
variable {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) (j : ℤ) {L₁ N₁ : ℕ}
variable {F} {j}
end Dict
end Formalism.MainNotions.SelectionLemmas.Pf.TE


