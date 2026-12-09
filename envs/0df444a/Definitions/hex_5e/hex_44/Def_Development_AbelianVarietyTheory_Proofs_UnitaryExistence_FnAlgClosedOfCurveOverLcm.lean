-- Prove2me | Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FnAlgClosedOfCurveOverLcm
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FnAlgClosedOfCurveOverLcm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T00:10:28.622619+00:00
-- url     : https://prove2.me/theorems/5e44357e-d433-5f68-b083-69fd4acc40d5
-- title:
--   Fn Alg Closed Of Curve Over Lcm
-- statement:
--   Definitions and structural lemmas for Fn Alg Closed Of Curve Over Lcm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FnAlgClosedOfCurveOverLcm.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PeriodSpacesFixedByCmCurveTorsionFixingAutomorphStatement
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoeffFieldAlgClosedInFunctionFieldOfAutFixPeriodStatement
import Definitions.hex_e9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
namespace GlobalTheory.CompRat
end GlobalTheory.CompRat


