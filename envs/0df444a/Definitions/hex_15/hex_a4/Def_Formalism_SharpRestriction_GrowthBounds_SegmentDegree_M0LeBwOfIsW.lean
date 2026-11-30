-- Prove2me | Definitions.hex_15.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_M0LeBwOfIsW
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_M0LeBwOfIsW
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:27:57.842109+00:00
-- url     : https://prove2.me/theorems/15a4ec54-12d4-51ba-9887-f9bbe4564c55
-- title:
--   M0 Le Bw Of Is W
-- statement:
--   Definitions and structural lemmas for M0 Le Bw Of Is W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/M0LeBwOfIsW.lean

import Definitions.hex_65.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialDegreeAtW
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
section CD
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
end CD
end Formalism.MainNotions.SelectionLemmas.Pf


