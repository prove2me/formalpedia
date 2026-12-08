-- Prove2me | Definitions.hex_10.hex_52.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_leftHandSide_v2
-- name    : EffectiveSubspace_Arithmetic_Roth_Subspace_leftHandSide_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:36.655784+00:00
-- url     : https://prove2.me/theorems/1052a90c-7622-5e11-951f-a3513f7c0603
-- title:
--   Left-hand side of the subspace inequality
-- statement:
--   The product, over infinite places and over a finite set of places, of normalized values of chosen linear forms at a point.
-- source:
--   alpo.ge/statements_only, EffectiveSubspace.lean:33

import Mathlib
import Definitions.hex_58.hex_bb.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_finiteNorm_v2
import Definitions.hex_65.hex_d0.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_infiniteNorm_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveSubspace
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def leftHandSide {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (fF v i) ⬝ᵥ x) / finiteNorm v x


