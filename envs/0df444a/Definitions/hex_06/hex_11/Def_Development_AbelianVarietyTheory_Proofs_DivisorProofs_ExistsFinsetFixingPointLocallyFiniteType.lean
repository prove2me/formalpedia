-- Prove2me | Definitions.hex_06.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetFixingPointLocallyFiniteType
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetFixingPointLocallyFiniteType
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:55:04.158487+00:00
-- url     : https://prove2.me/theorems/06119551-4db0-5885-8606-3b8df9277116
-- title:
--   Exists Finset Fixing Point Locally Finite Type
-- statement:
--   Definitions and structural lemmas for Exists Finset Fixing Point Locally Finite Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetFixingPointLocallyFiniteType.lean

import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_e2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFieldOfValues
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
namespace GlobalTheory.PtFin
end GlobalTheory.PtFin


