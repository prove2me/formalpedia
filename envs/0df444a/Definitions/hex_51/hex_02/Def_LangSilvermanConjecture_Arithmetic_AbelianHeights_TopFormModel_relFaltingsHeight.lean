-- Prove2me | Definitions.hex_51.hex_02.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_relFaltingsHeight
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_relFaltingsHeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:01.860212+00:00
-- url     : https://prove2.me/theorems/5102a355-2332-578d-a03e-b32e0eaa5597
-- title:
--   Relative Faltings height of a model
-- statement:
--   The negative of the sum of the finite log norm total and the archimedean terms, which are half the log of squared norms over all complex embeddings.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:90

import Mathlib
import Definitions.hex_ac.hex_fb.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_archSqNorm
import Definitions.hex_95.hex_62.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_finLogNormSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open NumberField Height Module IsDedekindDomain MvPolynomial
variable {g : ℕ}
namespace TopFormModel
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)

def relFaltingsHeight : EReal :=
  -(m.finLogNormSum + ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm s))


