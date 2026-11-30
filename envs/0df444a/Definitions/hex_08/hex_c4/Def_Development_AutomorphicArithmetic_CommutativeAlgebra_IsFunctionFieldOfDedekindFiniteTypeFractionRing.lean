-- Prove2me | Definitions.hex_08.hex_c4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldOfDedekindFiniteTypeFractionRing
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldOfDedekindFiniteTypeFractionRing
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:20:01.721755+00:00
-- url     : https://prove2.me/theorems/08c486cf-7a62-5e35-877c-b08a123e37f0
-- title:
--   Is Function Field Of Dedekind Finite Type Fraction Ring
-- statement:
--   Definitions and structural lemmas for Is Function Field Of Dedekind Finite Type Fraction Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFunctionFieldOfDedekindFiniteTypeFractionRing.lean

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_94.hex_fe.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldFractionRingOfDedekindFiniteType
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


