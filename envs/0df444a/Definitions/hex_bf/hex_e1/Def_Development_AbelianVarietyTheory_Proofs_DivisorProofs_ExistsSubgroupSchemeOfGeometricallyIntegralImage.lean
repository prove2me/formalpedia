-- Prove2me | Definitions.hex_bf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupSchemeOfGeometricallyIntegralImage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupSchemeOfGeometricallyIntegralImage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:56:05.631909+00:00
-- url     : https://prove2.me/theorems/bfe13f4b-cc3d-5d36-81c4-590c9a1fa6a8
-- title:
--   Exists Subgroup Scheme Of Geometrically Integral Image
-- statement:
--   Definitions and structural lemmas for Exists Subgroup Scheme Of Geometrically Integral Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubgroupSchemeOfGeometricallyIntegralImage.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_93.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftOfReducedOfSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AV.AbVar
end GlobalTheory.AV.AbVar


