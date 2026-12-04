-- Prove2me | Definitions.hex_4a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameMembership
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameMembership
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:38:30.162215+00:00
-- url     : https://prove2.me/theorems/4ad8cf3a-a9b7-52e7-a051-20d1f8fd692f
-- title:
--   Subbundle Frame Membership
-- statement:
--   Definitions and structural lemmas for Subbundle Frame Membership, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubbundleFrameMembership.lean

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM)
namespace GlobalTheory.VB
end GlobalTheory.VB


