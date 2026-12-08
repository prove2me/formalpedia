-- Prove2me | Definitions.hex_00.hex_0e.Def_BombieriLangHeights_Arithmetic_Brody_cone
-- name    : BombieriLangHeights_Arithmetic_Brody_cone
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:49.596111+00:00
-- url     : https://prove2.me/theorems/000e13db-04f0-5e06-a976-e0013615c4ff
-- title:
--   Cone of a polynomial system
-- statement:
--   The set of nonzero tuples on which the polynomials $E$ vanish and at least one polynomial in $B$ does not.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:287

import Mathlib
import Definitions.hex_a1.hex_a0.Def_BombieriLangHeights_Arithmetic_Brody_value

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.Brody
open MvPolynomial NumberField Module Height IsDedekindDomain Filter
variable {M r s : ℕ}

def cone {R : Type} [CommRing R] (θ : R) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) : Set (Fin (M + 1) → R) :=
  {y | y ≠ 0 ∧ (∀ i, value θ y (E i) = 0) ∧ ∃ j, value θ y (B j) ≠ 0}


