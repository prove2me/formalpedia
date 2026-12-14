-- Prove2me | Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinatesDescendAlongProperMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinatesDescendAlongProperMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:58:43.739341+00:00
-- url     : https://prove2.me/theorems/c55ff98e-14b1-5fdf-bbe7-83a938d4d99a
-- title:
--   Etale Coordinates Descend Along Proper Map
-- statement:
--   Definitions and structural lemmas for Etale Coordinates Descend Along Proper Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoordinatesDescendAlongProperMap.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_d3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolatedInFibreCoordinateMapAffineSpaceStatement
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatChartEtaleOfQuasiFiniteAtStatement
import Definitions.hex_27.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNhdsAffineSpaceMapOfFlatBaseChangeStatement
import Definitions.hex_0c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyPulledBackNearPointOfEtaleCoordinatesStatement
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


