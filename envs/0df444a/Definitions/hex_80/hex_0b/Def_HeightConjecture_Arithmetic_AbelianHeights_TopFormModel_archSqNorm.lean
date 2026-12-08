-- Prove2me | Definitions.hex_80.hex_0b.Def_HeightConjecture_Arithmetic_AbelianHeights_TopFormModel_archSqNorm
-- name    : HeightConjecture_Arithmetic_AbelianHeights_TopFormModel_archSqNorm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:50.452562+00:00
-- url     : https://prove2.me/theorems/800bcb68-6b09-5e30-ba2a-1b8eba7c9895
-- title:
--   Archimedean squared norm of a top form
-- statement:
--   For an embedding $s : L \to \mathbb{C}$, an extended nonnegative real defined as an integral over $\mathbb{C}^g$ of the sum of squared absolute values of the coefficient over compatible embeddings.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:30

import Mathlib
import Definitions.hex_90.hex_3e.Def_HeightConjecture_Arithmetic_AbelianHeights_TopFormModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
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


