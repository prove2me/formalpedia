-- Prove2me | Definitions.hex_7b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfIsogenyIntertwines
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfIsogenyIntertwines
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:41:59.634486+00:00
-- url     : https://prove2.me/theorems/7b8dbb62-a37c-54e7-9ced-942e65ee13cb
-- title:
--   Charpoly Eq Of Isogeny Intertwines
-- statement:
--   Definitions and structural lemmas for Charpoly Eq Of Isogeny Intertwines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyEqOfIsogenyIntertwines.lean

import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyEndCharpolySpecStatement
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyCompIffAndDegreeMul
import Definitions.hex_72.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrank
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


