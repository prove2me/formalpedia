-- Prove2me | Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:06:27.786407+00:00
-- url     : https://prove2.me/theorems/ecd3f5ae-8e26-5874-aedd-4ef305b055c9
-- title:
--   Disc Power Monomial Mem Supported
-- statement:
--   Definitions and structural lemmas for Disc Power Monomial Mem Supported, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean

import Definitions.hex_2e.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerTimesMonomial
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
section Ctx
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
end Ctx
end Formalism.MainNotions.SelectionLemmas.Pf


