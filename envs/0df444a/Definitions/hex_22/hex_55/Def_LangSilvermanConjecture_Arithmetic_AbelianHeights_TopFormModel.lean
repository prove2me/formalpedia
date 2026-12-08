-- Prove2me | Definitions.hex_22.hex_55.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:18.039105+00:00
-- url     : https://prove2.me/theorems/2255796b-a15b-5aab-853f-b8c6d389336b
-- title:
--   Model for a top differential form
-- statement:
--   A finitely generated subalgebra of a field extension $K/L$ with fraction field $K$, a transcendence basis of $g$ coordinates, and a nonzero coefficient, describing a top-degree differential form.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:17

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open NumberField Height Module IsDedekindDomain MvPolynomial
variable {g : ℕ}

structure TopFormModel (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) where
  ring : Subalgebra L K
  ring_fg : ring.FG
  isFractionRing : IsFractionRing ring K
  coord : Fin g → ring
  isTranscendenceBasis : IsTranscendenceBasis L fun j => (coord j : K)
  coeff : ring
  coeff_ne_zero : coeff ≠ 0


