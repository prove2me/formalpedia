-- Prove2me | Definitions.hex_c9.hex_8e.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_Regular
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_Regular
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:42.011981+00:00
-- url     : https://prove2.me/theorems/c98e894b-14d0-5aa9-8cd0-f885f37ba328
-- title:
--   Top form model has finite positive archimedean norms
-- statement:
--   A predicate saying the archimedean squared norm is strictly positive and finite at every complex embedding of $L$.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:35

import Mathlib
import Definitions.hex_ac.hex_fb.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_archSqNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open NumberField Height Module IsDedekindDomain MvPolynomial
variable {g : ℕ}
namespace TopFormModel
variable {L K : Type} [Field L] [Field K] [Algebra L K] (m : TopFormModel L K g)

def Regular : Prop := ∀ s : L →+* ℂ, 0 < m.archSqNorm s ∧ m.archSqNorm s < ⊤


