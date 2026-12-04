-- Prove2me | Definitions.hex_b4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvalRegularFunctionsAtFieldPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvalRegularFunctionsAtFieldPoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:29:21.910653+00:00
-- url     : https://prove2.me/theorems/b4bb5229-9b57-5cde-928c-a91e286946ed
-- title:
--   Exists Eval Regular Functions At Field Point
-- statement:
--   Definitions and structural lemmas for Exists Eval Regular Functions At Field Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvalRegularFunctionsAtFieldPoint.lean

import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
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
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
namespace GlobalTheory.FlagPush
end GlobalTheory.FlagPush


