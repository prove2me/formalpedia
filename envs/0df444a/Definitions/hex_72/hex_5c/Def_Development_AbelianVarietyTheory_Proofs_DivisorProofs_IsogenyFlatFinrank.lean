-- Prove2me | Definitions.hex_72.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrank
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrank
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:00:23.410222+00:00
-- url     : https://prove2.me/theorems/725c2e41-ce9f-5766-ad50-6d5c59a98b08
-- title:
--   Isogeny Flat Finrank
-- statement:
--   Definitions and structural lemmas for Isogeny Flat Finrank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyFlatFinrank.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDimLeOfFiniteAndOfSurjectiveStatement
import Definitions.hex_6c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIsIntegralNoetherianCompactStatement
import Definitions.hex_29.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSurjectiveGeomFibre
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


