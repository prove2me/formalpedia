-- Prove2me | Definitions.hex_91.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SelIsComplRestrictSupport
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SelIsComplRestrictSupport
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T09:12:48.973092+00:00
-- url     : https://prove2.me/theorems/91ef98fe-c808-4524-8e07-43c226cf727a
-- title:
--   Sel Is Compl Restrict Support
-- statement:
--   Definitions and structural lemmas for Sel Is Compl Restrict Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SelIsComplRestrictSupport.lean

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_73.hex_08.Def_Lemmata_ComplementLifts_ComplLift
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
open Formalism.MainNotions.G
section DVR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ : Type}
end DVR
end Formalism.MainNotions.SelectionLemmas.Pf


