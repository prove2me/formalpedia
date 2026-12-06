-- Prove2me | Definitions.hex_7a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPullbackCancelRight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPullbackCancelRight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:04:51.752568+00:00
-- url     : https://prove2.me/theorems/7a791c25-070f-5e68-8d05-1515c6d5e9c7
-- title:
--   Theta Pullback Cancel Right
-- statement:
--   Definitions and structural lemmas for Theta Pullback Cancel Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaPullbackCancelRight.lean

import Mathlib
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
set_option autoImplicit false
open Limits (pullback)
namespace GlobalTheory.PPAS
end GlobalTheory.PPAS


