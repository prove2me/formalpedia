-- Prove2me | Definitions.hex_21.hex_14.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CurvePicardOfSelmerPicardOfModelCurve
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_CurvePicardOfSelmerPicardOfModelCurve
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T18:06:23.608437+00:00
-- url     : https://prove2.me/theorems/211436ac-f13c-547d-b154-eef5b0619aee
-- title:
--   Curve Picard Of Selmer Picard Of Model Curve
-- statement:
--   Definitions and structural lemmas for Curve Picard Of Selmer Picard Of Model Curve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CurvePicardOfSelmerPicardOfModelCurve.lean

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_b0.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafPicCut
import Definitions.hex_55.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveVCut
import Definitions.hex_94.hex_fe.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldFractionRingOfDedekindFiniteType
import Definitions.hex_b0.hex_bd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldAndChartsOfIsCurveOfIsUnit
import Definitions.hex_26.hex_de.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOfCharts
import Definitions.hex_61.hex_da.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOfFiniteExtension
import Definitions.hex_6e.hex_9a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FinitePicTorsionOfFiniteKummerSelmer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GroundTheory.FunctionField UpperTheory.Et.Sel LateralTheory.E.E4
open scoped TensorProduct


