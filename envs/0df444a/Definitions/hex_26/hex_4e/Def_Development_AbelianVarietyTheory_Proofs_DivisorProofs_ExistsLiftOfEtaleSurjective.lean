-- Prove2me | Definitions.hex_26.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftOfEtaleSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftOfEtaleSurjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:43:49.562626+00:00
-- url     : https://prove2.me/theorems/264edd95-090e-530e-9691-4c170a3d5b45
-- title:
--   Exists Lift Of Etale Surjective
-- statement:
--   Definitions and structural lemmas for Exists Lift Of Etale Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftOfEtaleSurjective.lean

import Definitions.hex_9d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedSpaceOfIsConnected
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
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
namespace GlobalTheory
end GlobalTheory


