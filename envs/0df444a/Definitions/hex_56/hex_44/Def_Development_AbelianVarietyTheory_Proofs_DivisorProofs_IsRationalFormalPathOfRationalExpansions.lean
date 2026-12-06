-- Prove2me | Definitions.hex_56.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRationalFormalPathOfRationalExpansions
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRationalFormalPathOfRationalExpansions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:26:15.790929+00:00
-- url     : https://prove2.me/theorems/5644e6c8-3684-588b-b07b-097422d61624
-- title:
--   Is Rational Formal Path Of Rational Expansions
-- statement:
--   Definitions and structural lemmas for Is Rational Formal Path Of Rational Expansions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRationalFormalPathOfRationalExpansions.lean

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_9a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalSectionAtRingPointSpMapCompRestrictStalkStatement
import Definitions.hex_77.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRatIffExistsRatFunc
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
namespace GlobalTheory.Nef
end GlobalTheory.Nef


