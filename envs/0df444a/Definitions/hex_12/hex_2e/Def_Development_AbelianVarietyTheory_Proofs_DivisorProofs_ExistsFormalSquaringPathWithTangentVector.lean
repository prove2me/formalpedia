-- Prove2me | Definitions.hex_12.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalSquaringPathWithTangentVector
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalSquaringPathWithTangentVector
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:31:22.457807+00:00
-- url     : https://prove2.me/theorems/122ea550-d3c3-5eb0-be97-37c618e3e147
-- title:
--   Exists Formal Squaring Path With Tangent Vector
-- statement:
--   Definitions and structural lemmas for Exists Formal Squaring Path With Tangent Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormalSquaringPathWithTangentVector.lean

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPathFormallySmoothRingStatement
import Definitions.hex_9a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalSectionAtRingPointSpMapCompRestrictStalkStatement
import Definitions.hex_b9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGroupSchemeUnitStalkDataStatement
import Definitions.hex_da.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkDerivationOfLieSheafSectionsStatement
import Definitions.hex_68.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallySmoothStalkUnitSmoothGroupSchemeStatement
import Definitions.hex_c6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeSquaringCotangentEqTwoStatement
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


