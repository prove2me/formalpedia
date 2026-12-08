-- Prove2me | Definitions.hex_9f.hex_4d.Def_BombieriLangHeights_AbcStatement_Pair_truncCount
-- name    : BombieriLangHeights_AbcStatement_Pair_truncCount
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:38.14302+00:00
-- url     : https://prove2.me/theorems/9f4db13f-325f-57d6-9756-ba3eb5c04bc0
-- title:
--   Truncated counting function
-- statement:
--   The sum of log norms of primes where the polynomials are small relative to coordinates, divided by the field degree.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:107

import Mathlib
import Definitions.hex_6b.hex_4e.Def_BombieriLangHeights_AbcStatement_Pair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module MvPolynomial
namespace Pair
variable (P : Pair)

noncomputable def truncCount {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F


