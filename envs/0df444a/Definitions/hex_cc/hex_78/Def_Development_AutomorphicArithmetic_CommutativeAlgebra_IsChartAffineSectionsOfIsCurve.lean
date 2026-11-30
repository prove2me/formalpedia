-- Prove2me | Definitions.hex_cc.hex_78.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsChartAffineSectionsOfIsCurve
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_IsChartAffineSectionsOfIsCurve
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:41:12.088419+00:00
-- url     : https://prove2.me/theorems/cc789c8c-9e7c-59a7-b84f-f43073dcac08
-- title:
--   Is Chart Affine Sections Of Is Curve
-- statement:
--   Definitions and structural lemmas for Is Chart Affine Sections Of Is Curve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsChartAffineSectionsOfIsCurve.lean

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_e7.hex_bc.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsCurvePullbackOfIsCurveBaseChange
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsDedekindDomainAffineSectionsOfIsCurve
import Definitions.hex_ae.hex_e1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BaseChangeAffineSectionsSubalgebraTensor
import Definitions.hex_71.hex_a1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SurjectiveOfIsPullbackSpecFieldExt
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


