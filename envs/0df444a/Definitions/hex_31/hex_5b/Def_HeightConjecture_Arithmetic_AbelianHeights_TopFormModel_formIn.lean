-- Prove2me | Definitions.hex_31.hex_5b.Def_HeightConjecture_Arithmetic_AbelianHeights_TopFormModel_formIn
-- name    : HeightConjecture_Arithmetic_AbelianHeights_TopFormModel_formIn
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:51.602576+00:00
-- url     : https://prove2.me/theorems/315bdea0-0989-5985-963c-9561b623969e
-- title:
--   Form attached to a top-form model
-- statement:
--   A differential form built from a coefficient and a wedge product of Kaehler differentials of coordinates, base changed to an extension of the fields.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:43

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
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)

def formIn (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K'] : ⋀[K']^g Ω[K'⁄L'] :=
  algebraMap K K' (m.coeff : K) • exteriorPower.ιMulti K' g
    (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K)))


