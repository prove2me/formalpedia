-- Prove2me | Definitions.hex_7e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmCurveHomExistsPureTypeVectorAnyLevel
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmCurveHomExistsPureTypeVectorAnyLevel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-25T15:19:28.826662+00:00
-- url     : https://prove2.me/theorems/7e617664-c08b-4b64-9364-6fd98743c028
-- title:
--   Cm Curve Hom Exists Pure Type Vector Any Level
-- statement:
--   Definitions and structural lemmas for Cm Curve Hom Exists Pure Type Vector Any Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CmCurveHomExistsPureTypeVectorAnyLevel.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_28.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueLinearLiftUniformisedFibres
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_70.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmEllipticCurveHomExistsPureTypeVector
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
namespace GlobalTheory.CurveHomLiftAnyLevel
open UniformLift CurveHomLift
end GlobalTheory.CurveHomLiftAnyLevel


