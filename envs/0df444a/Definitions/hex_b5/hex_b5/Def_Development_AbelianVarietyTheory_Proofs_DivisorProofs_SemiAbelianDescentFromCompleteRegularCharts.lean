-- Prove2me | Definitions.hex_b5.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescentFromCompleteRegularCharts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescentFromCompleteRegularCharts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:01:27.423496+00:00
-- url     : https://prove2.me/theorems/b5b5377a-4d09-55ad-8e9b-db003065ffc4
-- title:
--   Semi Abelian Descent From Complete Regular Charts
-- statement:
--   Definitions and structural lemmas for Semi Abelian Descent From Complete Regular Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianDescentFromCompleteRegularCharts.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_54.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendsToSemiAbelianOfLocallyNormalNoetherianStatement
import Definitions.hex_ba.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianExtensionNearPointStatement
import Definitions.hex_92.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpPullbackCompletionChartToExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
namespace GlobalTheory.Desc
end GlobalTheory.Desc


