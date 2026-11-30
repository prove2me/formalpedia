-- Prove2me | Definitions.hex_49.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamMZero
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamMZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:23:12.083412+00:00
-- url     : https://prove2.me/theorems/4916a092-1c25-5513-932a-64dd3dd876c9
-- title:
--   Lam MZero
-- statement:
--   Definitions and structural lemmas for Lam MZero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LamMZero.lean

import Definitions.hex_2a.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamImgApply
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Definitions.hex_43.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation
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
end Formalism.MainNotions.SelectionLemmas.Pf


