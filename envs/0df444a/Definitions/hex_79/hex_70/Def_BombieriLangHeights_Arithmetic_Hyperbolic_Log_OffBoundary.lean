-- Prove2me | Definitions.hex_79.hex_70.Def_BombieriLangHeights_Arithmetic_Hyperbolic_Log_OffBoundary
-- name    : BombieriLangHeights_Arithmetic_Hyperbolic_Log_OffBoundary
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:29.505093+00:00
-- url     : https://prove2.me/theorems/7970a025-7aef-5254-9d75-8b2f0c519a47
-- title:
--   Point avoids the boundary for a valuation ring
-- statement:
--   A predicate on a coordinate vector $x$ and a valuation subring $O$ saying that, in any chart where $x$ is integral, some defining polynomial has valuation at least 1 there.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:257

import Mathlib
import Definitions.hex_6b.hex_4e.Def_BombieriLangHeights_AbcStatement_Pair
import Definitions.hex_ac.hex_06.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Site

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
open MvPolynomial Filter CategoryTheory AlgebraicGeometry
namespace Arithmetic.Hyperbolic.Log
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def OffBoundary (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)


