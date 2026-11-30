-- Prove2me | Definitions.hex_f7.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DivMulSubLeDivSubDiv
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DivMulSubLeDivSubDiv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:46.371644+00:00
-- url     : https://prove2.me/theorems/f736449b-6a45-5b3a-ac40-25d3f1dbcc4e
-- title:
--   Div Mul Sub Le Div Sub Div
-- statement:
--   Definitions and structural lemmas for Div Mul Sub Le Div Sub Div, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DivMulSubLeDivSubDiv.lean

import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section Pad
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
end Pad
end Formalism.MainNotions.SelectionLemmas.Pf


