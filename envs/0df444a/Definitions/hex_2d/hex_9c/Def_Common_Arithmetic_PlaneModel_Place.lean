-- Prove2me | Definitions.hex_2d.hex_9c.Def_Common_Arithmetic_PlaneModel_Place
-- name    : Common_Arithmetic_PlaneModel_Place
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:26.192488+00:00
-- url     : https://prove2.me/theorems/2d9c512c-74d5-5ce0-840f-f7bc64952864
-- title:
--   Place of a field
-- statement:
--   The type of surjective integer-valued valuations on a field $\Omega$ that are trivial on the algebraic numbers.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:53 (identical copy shared by EffectiveMordell.lean, EffectiveMordellSharp.lean, MordellPlaneCurves.lean)

import Mathlib
import Definitions.hex_33.hex_3c.Def_Common_Arithmetic_PlaneModel_AlgebraicNumbers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace Arithmetic.PlaneModel
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero
variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Place := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}


