-- Prove2me | Definitions.hex_95.hex_62.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_finLogNormSum
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_finLogNormSum
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:10.211808+00:00
-- url     : https://prove2.me/theorems/956216c1-dcbd-514b-bc28-e0873c65b6db
-- title:
--   Sum of finite log norms
-- statement:
--   The extended real obtained by summing the positive parts of the local finite log norms over all finite places, minus the sum of their negative parts.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:86

import Mathlib
import Definitions.hex_d4.hex_ea.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_finLogNorm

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

def finLogNormSum : EReal :=
  ((∑' w : HeightOneSpectrum (𝓞 L), (m.finLogNorm w).toENNReal : ENNReal) : EReal) -
    ((∑' w : HeightOneSpectrum (𝓞 L), (-m.finLogNorm w).toENNReal : ENNReal) : EReal)


