-- Prove2me | Definitions.hex_6c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExistsAmpleClass
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExistsAmpleClass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:57:08.472196+00:00
-- url     : https://prove2.me/theorems/6cdb31eb-fa7e-59ef-b2f4-42b86baff60d
-- title:
--   Abelian Variety Exists Ample Class
-- statement:
--   Definitions and structural lemmas for Abelian Variety Exists Ample Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyExistsAmpleClass.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_0c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRelAmpleOfIsProjBy
import Definitions.hex_f5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIsProjectiveOverRingByCharts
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
namespace GlobalTheory.AV
end GlobalTheory.AV


