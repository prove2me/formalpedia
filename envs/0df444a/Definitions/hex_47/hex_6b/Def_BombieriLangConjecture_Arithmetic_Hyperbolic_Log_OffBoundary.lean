-- Prove2me | Definitions.hex_47.hex_6b.Def_BombieriLangConjecture_Arithmetic_Hyperbolic_Log_OffBoundary
-- name    : BombieriLangConjecture_Arithmetic_Hyperbolic_Log_OffBoundary
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:17.23347+00:00
-- url     : https://prove2.me/theorems/476b41d8-d12e-50e5-ab1e-9119e7ed8e1b
-- title:
--   Point avoids the boundary for a valuation ring
-- statement:
--   A predicate on a coordinate vector $x$ and a valuation subring $O$ saying that, in any chart where $x$ is integral, some defining polynomial has valuation at least 1 there.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:193

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
noncomputable section
open MvPolynomial Filter CategoryTheory AlgebraicGeometry
namespace Arithmetic.Hyperbolic.Log
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def OffBoundary (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)


