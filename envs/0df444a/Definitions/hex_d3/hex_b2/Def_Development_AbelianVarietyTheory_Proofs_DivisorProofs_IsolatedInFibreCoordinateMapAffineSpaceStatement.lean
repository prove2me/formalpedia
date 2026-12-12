-- Prove2me | Definitions.hex_d3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolatedInFibreCoordinateMapAffineSpaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolatedInFibreCoordinateMapAffineSpaceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:37:30.765856+00:00
-- url     : https://prove2.me/theorems/d3b268fe-283f-53c3-a86e-31a86c75a0a3
-- title:
--   Isolated In Fibre Coordinate Map Affine Space Statement
-- statement:
--   Definitions and structural lemmas for Isolated In Fibre Coordinate Map Affine Space Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsolatedInFibreCoordinateMapAffineSpaceStatement.lean

import Mathlib
import Definitions.hex_5d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolatedInFibreCoordinateMapAffineSpace
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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


