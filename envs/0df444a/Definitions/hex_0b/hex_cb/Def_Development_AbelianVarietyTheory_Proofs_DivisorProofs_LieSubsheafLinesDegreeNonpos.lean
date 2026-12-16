-- Prove2me | Definitions.hex_0b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSubsheafLinesDegreeNonpos
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSubsheafLinesDegreeNonpos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:51:30.95556+00:00
-- url     : https://prove2.me/theorems/0bcbedef-aa96-55ce-bddd-ecbd97199f4b
-- title:
--   Lie Subsheaf Lines Degree Nonpos
-- statement:
--   Definitions and structural lemmas for Lie Subsheaf Lines Degree Nonpos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieSubsheafLinesDegreeNonpos.lean

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_af.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalSquaringPathWithTangentVectorStatement
import Definitions.hex_9c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfIsSemiAbelianStatement
import Definitions.hex_a5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentConstantPathEqZeroStatement
import Definitions.hex_19.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFormalPathEqScalingValuationRingPathStatement
import Definitions.hex_5d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRationalFormalPathOfIntegralAllPlacesStatement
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


