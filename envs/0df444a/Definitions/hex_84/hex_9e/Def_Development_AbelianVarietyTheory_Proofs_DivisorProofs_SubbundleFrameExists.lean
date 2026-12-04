-- Prove2me | Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:06:35.86185+00:00
-- url     : https://prove2.me/theorems/849eaec1-bf4a-5226-a16c-d306691860be
-- title:
--   Subbundle Frame Exists
-- statement:
--   Definitions and structural lemmas for Subbundle Frame Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubbundleFrameExists.lean

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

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
open GlobalTheory.QCoh (appLinear appLinear_apply)
open GlobalTheory.Twist (app_resM)
end GlobalTheory.VB


