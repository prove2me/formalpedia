-- Prove2me | Definitions.hex_71.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamDegStLogOm
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamDegStLogOm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:06:53.994869+00:00
-- url     : https://prove2.me/theorems/71834409-c80c-5d05-9845-cf42bdc2cac3
-- title:
--   Lam Deg St Log Om
-- statement:
--   Definitions and structural lemmas for Lam Deg St Log Om, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LamDegStLogOm.lean

import Mathlib
import Definitions.hex_db.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmLieLineDegreeOfEigenLineDegreeFormulaStatement
import Definitions.hex_bf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmEigenLineDegreeFormulaStatement
import Definitions.hex_b6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmEllipticCurveExistsOfUniformisationStatement
import Definitions.hex_d6.hex_29.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvrStatement
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF


