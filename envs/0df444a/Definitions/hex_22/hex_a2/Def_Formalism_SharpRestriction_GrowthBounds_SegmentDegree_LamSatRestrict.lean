-- Prove2me | Definitions.hex_22.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamSatRestrict
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamSatRestrict
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:50:04.846098+00:00
-- url     : https://prove2.me/theorems/22a2bdda-5cb2-5ef0-9994-fed856353ca0
-- title:
--   Lam Sat Restrict
-- statement:
--   Definitions and structural lemmas for Lam Sat Restrict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LamSatRestrict.lean

import Definitions.hex_e4.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestLamOfRests
import Definitions.hex_91.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SelIsComplRestrictSupport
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


