-- Prove2me | Definitions.hex_c5.hex_7f.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_placeOrder
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_placeOrder
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:48.485593+00:00
-- url     : https://prove2.me/theorems/c57f63f7-88b4-5928-9a0d-968c4c65e07c
-- title:
--   Order of an element at a place
-- statement:
--   The valuation order of a field element at a finite place of a number field, as an integer.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:39

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open NumberField Height Module IsDedekindDomain MvPolynomial
variable {g : ℕ}

def placeOrder {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (c : L) : ℤ :=
  -WithZero.log (w.valuation L c)


