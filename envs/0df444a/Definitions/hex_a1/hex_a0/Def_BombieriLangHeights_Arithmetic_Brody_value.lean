-- Prove2me | Definitions.hex_a1.hex_a0.Def_BombieriLangHeights_Arithmetic_Brody_value
-- name    : BombieriLangHeights_Arithmetic_Brody_value
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:39.237575+00:00
-- url     : https://prove2.me/theorems/a1a04b37-5373-59c6-9e7a-db490f30fc28
-- title:
--   Value of a polynomial at a tuple
-- statement:
--   The result of evaluating an integer polynomial with a distinguished variable at $\theta$ and the others at the entries of $y$.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:281

import Mathlib
import Definitions.hex_6b.hex_4e.Def_BombieriLangHeights_AbcStatement_Pair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.Brody
open MvPolynomial NumberField Module Height IsDedekindDomain Filter
variable {M r s : ℕ}

def value {R : Type} [CommRing R] (θ : R) (y : Fin (M + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : R :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim θ y) P


