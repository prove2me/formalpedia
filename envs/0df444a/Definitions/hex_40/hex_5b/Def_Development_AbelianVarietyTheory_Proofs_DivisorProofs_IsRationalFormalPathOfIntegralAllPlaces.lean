-- Prove2me | Definitions.hex_40.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRationalFormalPathOfIntegralAllPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRationalFormalPathOfIntegralAllPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:56:59.641339+00:00
-- url     : https://prove2.me/theorems/405be43e-af94-5b33-9880-1f461f4b2f42
-- title:
--   Is Rational Formal Path Of Integral All Places
-- statement:
--   Definitions and structural lemmas for Is Rational Formal Path Of Integral All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRationalFormalPathOfIntegralAllPlaces.lean

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_ac.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRationalFormalPathOfRationalExpansionsStatement
import Definitions.hex_7d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedDenominatorAlongValuationPathStatement
import Definitions.hex_58.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePlacesCentreOutsideOpenStatement
import Definitions.hex_9d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRationalPowerSeriesOfAdelicIntegralPositiveRadStatement
import Definitions.hex_9a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalSectionAtRingPointSpMapCompRestrictStalkStatement
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFunctionFieldOfOneVariableOfGenericPointOfCurvStatement
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldOneVariableTranscendentalFiniteAndEStatement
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


