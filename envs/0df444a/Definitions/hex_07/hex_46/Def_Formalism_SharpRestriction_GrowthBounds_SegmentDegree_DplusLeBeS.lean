-- Prove2me | Definitions.hex_07.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeS
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeS
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:07:04.540319+00:00
-- url     : https://prove2.me/theorems/074630dd-c3cb-4898-910c-6fe7493a9720
-- title:
--   Dplus Le Be S
-- statement:
--   Definitions and structural lemmas for Dplus Le Be S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DplusLeBeS.lean

import Definitions.hex_8f.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_PsiCutSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section Gen6
variable {N r : ℕ}
end Gen6
section Dat6
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (p K : ℕ)
end Dat6
end Formalism.MainNotions.SelectionLemmas.Pf


