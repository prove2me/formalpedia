-- Prove2me | Definitions.hex_c5.hex_cc.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_logNormSet
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_logNormSet
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:37.043182+00:00
-- url     : https://prove2.me/theorems/c5cca383-d43b-5377-8852-b3528079407f
-- title:
--   Set of normalized log norms for a top form
-- statement:
--   The set of normalized logarithms $\log$ values of nonzero elements $c$ of $L'$ such that $c$ times the model's top form lies in the log lattice.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:68

import Mathlib
import Definitions.hex_07.hex_ea.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_formIn
import Definitions.hex_08.hex_43.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_normalizedLogAbs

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

def logNormSet {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L'] [Field K'] [Algebra L' K']
    [Algebra K K'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L'))
    (O : ValuationSubring K') :
    Set ℝ :=
  {t : ℝ | ∃ c : L', c ≠ 0 ∧ InLogLattice O (algebraMap L' K' c) (m.formIn L' K') ∧
    t = normalizedLogAbs w w' c}


