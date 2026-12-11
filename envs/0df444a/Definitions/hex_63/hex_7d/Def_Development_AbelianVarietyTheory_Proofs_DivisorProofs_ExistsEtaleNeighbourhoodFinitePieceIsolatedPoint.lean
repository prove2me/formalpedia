-- Prove2me | Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleNeighbourhoodFinitePieceIsolatedPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleNeighbourhoodFinitePieceIsolatedPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:15:32.284196+00:00
-- url     : https://prove2.me/theorems/637dfb97-c85b-5c50-9e3b-f781801244a8
-- title:
--   Exists Etale Neighbourhood Finite Piece Isolated Point
-- statement:
--   Definitions and structural lemmas for Exists Etale Neighbourhood Finite Piece Isolated Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleNeighbourhoodFinitePieceIsolatedPoint.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_b3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenConnectedComponentOfIsLocallyNoetherian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.EtaleFinitePiece
end GlobalTheory.EtaleFinitePiece


