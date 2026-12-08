-- Prove2me | Definitions.hex_d4.hex_ea.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_finLogNorm
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_finLogNorm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:50.49757+00:00
-- url     : https://prove2.me/theorems/d4ea530f-b214-51fc-bccc-45e9aff8e3fe
-- title:
--   Infimum of local log norms at a place
-- statement:
--   The infimum, in the extended reals, over compatible field extensions and places above a given place, of quantities derived from the model's top form at that finite place.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:75

import Mathlib
import Definitions.hex_32.hex_5a.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_IsAbovePlace
import Definitions.hex_c5.hex_cc.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_logNormSet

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

def finLogNorm (w : HeightOneSpectrum (𝓞 L)) : EReal :=
  ⨅ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
    (K' : Type) (_ : Field K') (_ : Algebra L K') (_ : Algebra L' K') (_ : Algebra K K')
    (_ : IsScalarTower L L' K') (_ : IsScalarTower L K K') (w' : HeightOneSpectrum (𝓞 L'))
    (_ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')))
    (_ : IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤) (_ : IsAbovePlace w w'),
    ⨆ (O : ValuationSubring K') (_ : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
      (_ : ∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
      sInf ((fun t : ℝ => (t : EReal)) '' m.logNormSet w w' O)


