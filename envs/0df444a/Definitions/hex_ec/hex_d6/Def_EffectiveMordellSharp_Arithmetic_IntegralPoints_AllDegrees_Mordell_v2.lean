-- Prove2me | Definitions.hex_ec.hex_d6.Def_EffectiveMordellSharp_Arithmetic_IntegralPoints_AllDegrees_Mordell_v2
-- name    : EffectiveMordellSharp_Arithmetic_IntegralPoints_AllDegrees_Mordell_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:53.495124+00:00
-- url     : https://prove2.me/theorems/ecd61e6f-8b20-519c-a5a0-8cdf8703ac2c
-- title:
--   Effective Mordell height bound, all degrees
-- statement:
--   A statement bounding the height of rational points on plane curves over number fields in terms of degree, coefficient height and a field term.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:103

import Mathlib
import Definitions.hex_d6.hex_22.Def_Common_AbcStatement_absoluteLogHeight
import Definitions.hex_19.hex_70.Def_Common_Arithmetic_PlaneModel_HasLargeHeight
import Definitions.hex_c5.hex_c0.Def_EffectiveMordellSharp_Arithmetic_IntegralPoints_AllDegrees_fieldTerm_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace EffectiveMordellSharp
namespace Arithmetic.IntegralPoints.AllDegrees
open NumberField MvPolynomial Module IsDedekindDomain

def Mordell : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Common.Arithmetic.PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ),
  G.totalDegree ≤ δ → Common.Arithmetic.PlaneModel.HasLargeHeight (map i G) → (∀ m, Common.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → ∀ j,
    Common.AbcStatement.absoluteLogHeight (P j) ≤ (δ : ℝ) ^ 2 ^ 420 * (H + fieldTerm K)


