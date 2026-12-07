-- Prove2me | Definitions.hex_6c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialGoodReductionOfNeronOggShafarevich
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialGoodReductionOfNeronOggShafarevich
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:58:29.681868+00:00
-- url     : https://prove2.me/theorems/6cdd4c79-a53b-5b99-b943-402ad368ec40
-- title:
--   Potential Good Reduction Of Neron Ogg Shafarevich
-- statement:
--   Definitions and structural lemmas for Potential Good Reduction Of Neron Ogg Shafarevich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialGoodReductionOfNeronOggShafarevich.lean

import Mathlib
import Definitions.hex_0d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageInertiaOfPotentialGoodReductionStatement
import Definitions.hex_ce.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPotentialGoodReductionOfFiniteImageInertiaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
end GlobalTheory


