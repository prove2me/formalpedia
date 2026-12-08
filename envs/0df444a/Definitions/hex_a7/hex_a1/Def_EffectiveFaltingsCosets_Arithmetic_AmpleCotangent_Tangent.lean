-- Prove2me | Definitions.hex_a7.hex_a1.Def_EffectiveFaltingsCosets_Arithmetic_AmpleCotangent_Tangent
-- name    : EffectiveFaltingsCosets_Arithmetic_AmpleCotangent_Tangent
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:03.722541+00:00
-- url     : https://prove2.me/theorems/a7a19e67-bc46-5634-ac97-b051a0477088
-- title:
--   Tangency of two points
-- statement:
--   A predicate on points $x$ and $y$ saying $x\neq 0$, $x$ lies on the zero set of the polynomials, and $y$ satisfies the linearised equations at $x$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:83

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Arithmetic.AmpleCotangent
open NumberField Height Module MvPolynomial
variable {F : Type} [Field F] {r : ℕ} {ι : Type}

def Tangent (ρ : ι → MvPolynomial (Fin (r + 1)) F) {L : Type} [Field L] [Algebra F L] (x y : Fin (r + 1) → L) : Prop :=
  x ≠ 0 ∧ ∀ i, aeval x (ρ i) = 0 ∧ ∑ l, y l * aeval x (pderiv l (ρ i)) = 0


