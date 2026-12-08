-- Prove2me | Definitions.hex_aa.hex_85.Def_BombieriLangHeights_Arithmetic_HeightTransfer_count
-- name    : BombieriLangHeights_Arithmetic_HeightTransfer_count
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:11.415981+00:00
-- url     : https://prove2.me/theorems/aa854792-0e59-5a82-9c9f-0ae1ac8cc707
-- title:
--   Counting function of a variety
-- statement:
--   The sum over primes of log norms where the polynomials are small relative to the coordinates of a point.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:202

import Mathlib
import Definitions.hex_9f.hex_4d.Def_BombieriLangHeights_AbcStatement_Pair_truncCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.HeightTransfer
open MvPolynomial NumberField Module Height IsDedekindDomain
variable {M r : ℕ}

def count (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {F : Type} [Field F] [NumberField F]
    (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (aeval y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)


