-- Prove2me | Definitions.hex_21.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolAVPointDefinedOverOfCoordsProportional
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolAVPointDefinedOverOfCoordsProportional
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:52:15.765775+00:00
-- url     : https://prove2.me/theorems/212291f6-28ea-5b26-9209-fc44d4e72974
-- title:
--   Pol AVPoint Defined Over Of Coords Proportional
-- statement:
--   Definitions and structural lemmas for Pol AVPoint Defined Over Of Coords Proportional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolAVPointDefinedOverOfCoordsProportional.lean

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_11.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefOverOfFiniteOrbit
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCoordPtLocal
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc.Sep
end GlobalTheory.Poinc.Sep


