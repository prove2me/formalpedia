-- Prove2me | Definitions.hex_ac.hex_fb.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_archSqNorm
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_archSqNorm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:55.093544+00:00
-- url     : https://prove2.me/theorems/acfb4ae4-1b03-5f72-ac58-e68cc35c3d58
-- title:
--   Archimedean squared norm of a top form
-- statement:
--   For an embedding $s : L \to \mathbb{C}$, an extended nonnegative real defined as an integral over $\mathbb{C}^g$ of the sum of squared absolute values of the coefficient over compatible embeddings.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:30

import Mathlib
import Definitions.hex_22.hex_55.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel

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

def archSqNorm (s : L →+* ℂ) : ENNReal :=
  ∫⁻ z : Fin g → ℂ,
    ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
    (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2


