-- Prove2me | Definitions.hex_e6.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoClosedImmersionsSameGenericPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoClosedImmersionsSameGenericPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:19:31.791491+00:00
-- url     : https://prove2.me/theorems/e672c37f-6c02-5211-a78f-7372d246aa0b
-- title:
--   Exists Iso Closed Immersions Same Generic Point
-- statement:
--   Definitions and structural lemmas for Exists Iso Closed Immersions Same Generic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoClosedImmersionsSameGenericPoint.lean

import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
open Limits
namespace GlobalTheory
end GlobalTheory


