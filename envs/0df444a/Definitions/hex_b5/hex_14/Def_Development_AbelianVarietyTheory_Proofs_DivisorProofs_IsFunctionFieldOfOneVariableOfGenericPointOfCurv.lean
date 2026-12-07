-- Prove2me | Definitions.hex_b5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFunctionFieldOfOneVariableOfGenericPointOfCurv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFunctionFieldOfOneVariableOfGenericPointOfCurv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:13:04.656758+00:00
-- url     : https://prove2.me/theorems/b514c693-34ca-5734-b234-5a91f32d5158
-- title:
--   Is Function Field Of One Variable Of Generic Point Of Curv
-- statement:
--   Definitions and structural lemmas for Is Function Field Of One Variable Of Generic Point Of Curv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFunctionFieldOfOneVariableOfGenericPointOfCurv.lean

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_d1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegFunctionFieldEq
import Definitions.hex_c5.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgFunctionField
import Definitions.hex_19.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldOneVariableTranscendentalFiniteAndE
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
open scoped CategoryTheory.Obj RatFunc IntermediateField
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Nef.CurveFF
end GlobalTheory.Nef.CurveFF


