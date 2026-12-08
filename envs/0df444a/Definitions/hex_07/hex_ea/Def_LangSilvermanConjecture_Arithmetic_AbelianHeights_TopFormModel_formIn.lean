-- Prove2me | Definitions.hex_07.hex_ea.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_formIn
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_formIn
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:51.431487+00:00
-- url     : https://prove2.me/theorems/07ea2ddd-9a97-5e18-8cf3-227396b6c951
-- title:
--   Top form attached to a model
-- statement:
--   The top differential form in the wedge power of Kahler differentials built from the model's coefficient and coordinate functions, base changed to a larger field.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:64

import Mathlib
import Definitions.hex_b3.hex_b3.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_InLogLattice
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
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)

def formIn (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K'] : ⋀[K']^g Ω[K'⁄L'] :=
  algebraMap K K' (m.coeff : K) • exteriorPower.ιMulti K' g
    (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K)))


