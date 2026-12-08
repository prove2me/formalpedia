-- Prove2me | Definitions.hex_c3.hex_3f.Def_BombieriLangHeights_Arithmetic_Brody_boundary
-- name    : BombieriLangHeights_Arithmetic_Brody_boundary
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:55.478606+00:00
-- url     : https://prove2.me/theorems/c33f615a-9b46-5905-aa73-17eba406a358
-- title:
--   Boundary counting function
-- statement:
--   The sum over primes of log norms where the polynomials are small relative to the coordinates of a point.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:291

import Mathlib
import Definitions.hex_9f.hex_4d.Def_BombieriLangHeights_AbcStatement_Pair_truncCount
import Definitions.hex_a1.hex_a0.Def_BombieriLangHeights_Arithmetic_Brody_value

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.Brody
open MvPolynomial NumberField Module Height IsDedekindDomain Filter
variable {M r s : ℕ}

def boundary {F : Type} [Field F] [NumberField F] (θ : F) (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (e : Fin r → ℕ) (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (value θ y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)


