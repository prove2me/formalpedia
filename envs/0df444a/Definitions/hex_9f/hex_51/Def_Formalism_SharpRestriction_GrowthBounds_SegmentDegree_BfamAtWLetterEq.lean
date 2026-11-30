-- Prove2me | Definitions.hex_9f.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_BfamAtWLetterEq
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_BfamAtWLetterEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:53:46.045058+00:00
-- url     : https://prove2.me/theorems/9f511af5-b3ed-5b8d-9e7a-3f3f8201b26f
-- title:
--   Bfam At WLetter Eq
-- statement:
--   Definitions and structural lemmas for Bfam At WLetter Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/BfamAtWLetterEq.lean

import Definitions.hex_37.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestLamOf
import Definitions.hex_f7.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DivMulSubLeDivSubDiv
import Definitions.hex_64.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DistAddTwoLeOfSameVec
import Definitions.hex_24.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroModUniformiser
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
section LD
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (p K : ℕ)
end LD
end Formalism.MainNotions.SelectionLemmas.Pf


