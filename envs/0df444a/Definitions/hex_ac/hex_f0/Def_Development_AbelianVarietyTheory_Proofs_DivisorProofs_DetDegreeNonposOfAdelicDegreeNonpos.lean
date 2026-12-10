-- Prove2me | Definitions.hex_ac.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDegreeNonposOfAdelicDegreeNonpos
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDegreeNonposOfAdelicDegreeNonpos
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T15:10:19.473185+00:00
-- url     : https://prove2.me/theorems/acf06ce9-9624-55cf-9c78-c4d4837fbcf8
-- title:
--   Det Degree Nonpos Of Adelic Degree Nonpos
-- statement:
--   Definitions and structural lemmas for Det Degree Nonpos Of Adelic Degree Nonpos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDegreeNonposOfAdelicDegreeNonpos.lean

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_b2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculus
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFunctionFieldOfOneVariableOfGenericPointOfCurvStatement
import Definitions.hex_cc.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClosedPointIsCentreOfPlaceStatement
import Definitions.hex_cb.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundlePowSectionVanishingDegreePosStatement
import Definitions.hex_f7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetPowSectionRationalGenericPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc
namespace GlobalTheory.Nef
end GlobalTheory.Nef


