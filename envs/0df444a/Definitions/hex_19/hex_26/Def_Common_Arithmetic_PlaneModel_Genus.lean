-- Prove2me | Definitions.hex_19.hex_26.Def_Common_Arithmetic_PlaneModel_Genus
-- name    : Common_Arithmetic_PlaneModel_Genus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:15.6359+00:00
-- url     : https://prove2.me/theorems/19265d20-2f3c-5488-b5e1-54fd96483fb8
-- title:
--   Genus of a function field
-- statement:
--   A predicate that $\Omega$ has genus $g$: for divisors of large enough degree, the dimension of the Riemann-Roch space plus $g$ equals the degree plus one.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:55 (identical copy shared by EffectiveMordell.lean, EffectiveMordellSharp.lean, MordellPlaneCurves.lean)

import Mathlib
import Definitions.hex_2d.hex_9c.Def_Common_Arithmetic_PlaneModel_Place

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace Arithmetic.PlaneModel
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero
variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Genus (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
  (finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1


