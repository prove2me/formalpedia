-- Prove2me | Definitions.hex_7f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSheafSemiAbelianSemiNegOfIsAlgClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSheafSemiAbelianSemiNegOfIsAlgClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:19:04.038315+00:00
-- url     : https://prove2.me/theorems/7f386475-e689-5683-802e-62cee8a36a85
-- title:
--   Lie Sheaf Semi Abelian Semi Neg Of Is Alg Closed
-- statement:
--   Definitions and structural lemmas for Lie Sheaf Semi Abelian Semi Neg Of Is Alg Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieSheafSemiAbelianSemiNegOfIsAlgClosed.lean

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_f4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixFamilyDegreeLeRankMulLineBoundStatement
import Definitions.hex_5b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFrameAndLocalFramesAllPlacesStatement
import Definitions.hex_cc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDegreeNonposOfAdelicDegreeNonposStatement
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFunctionFieldOfOneVariableOfGenericPointOfCurvStatement
import Definitions.hex_58.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSubsheafLinesDegreeNonposStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc
set_option autoImplicit false
namespace GlobalTheory.Nef
end GlobalTheory.Nef


