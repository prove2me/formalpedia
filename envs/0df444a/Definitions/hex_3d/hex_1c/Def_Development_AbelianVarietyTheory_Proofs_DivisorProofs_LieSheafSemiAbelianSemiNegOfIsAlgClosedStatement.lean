-- Prove2me | Definitions.hex_3d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSheafSemiAbelianSemiNegOfIsAlgClosedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSheafSemiAbelianSemiNegOfIsAlgClosedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:56:38.527975+00:00
-- url     : https://prove2.me/theorems/3d1c87d6-5e0f-53be-b4e8-5880f72c7183
-- title:
--   Lie Sheaf Semi Abelian Semi Neg Of Is Alg Closed Statement
-- statement:
--   Definitions and structural lemmas for Lie Sheaf Semi Abelian Semi Neg Of Is Alg Closed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieSheafSemiAbelianSemiNegOfIsAlgClosedStatement.lean

import Mathlib
import Definitions.hex_7f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSheafSemiAbelianSemiNegOfIsAlgClosed
import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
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


