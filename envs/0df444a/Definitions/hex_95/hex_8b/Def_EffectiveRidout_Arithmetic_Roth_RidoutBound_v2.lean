-- Prove2me | Definitions.hex_95.hex_8b.Def_EffectiveRidout_Arithmetic_Roth_RidoutBound_v2
-- name    : EffectiveRidout_Arithmetic_Roth_RidoutBound_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:34.387232+00:00
-- url     : https://prove2.me/theorems/958b5a6f-6d3d-5c1d-acd4-b52e0e32aea5
-- title:
--   Effective Ridout bound for given degree
-- statement:
--   A predicate with parameters $d$, $\epsilon$, $C$. It says that for algebraic $\alpha$ of degree $d$, rationals $x/y$ with $\log y$ large enough satisfy a Ridout-type lower bound on the approximation error twisted by $S$-adic norms.
-- source:
--   alpo.ge/statements_only, EffectiveRidout.lean:30

import Mathlib
import Definitions.hex_c3.hex_02.Def_EffectiveRidout_Arithmetic_Roth_coefficientNorm_v2
import Definitions.hex_8a.hex_39.Def_EffectiveRidout_Arithmetic_Roth_logSum_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveRidout
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

def RidoutBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y → C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) < |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)


