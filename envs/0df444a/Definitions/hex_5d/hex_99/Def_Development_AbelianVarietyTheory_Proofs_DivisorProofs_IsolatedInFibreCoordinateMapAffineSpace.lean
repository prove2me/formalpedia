-- Prove2me | Definitions.hex_5d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolatedInFibreCoordinateMapAffineSpace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolatedInFibreCoordinateMapAffineSpace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:31:45.100274+00:00
-- url     : https://prove2.me/theorems/5d99e8fc-86b0-5806-8a79-44fcf24a5831
-- title:
--   Isolated In Fibre Coordinate Map Affine Space
-- statement:
--   Definitions and structural lemmas for Isolated In Fibre Coordinate Map Affine Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsolatedInFibreCoordinateMapAffineSpace.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_3a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenRangeEqInterPreimageEtaleUnivOpenStatement
import Definitions.hex_6d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperSurjectiveAffineChartBijectiveSectionsStatement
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


