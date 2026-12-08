-- Prove2me | Definitions.hex_ed.hex_3c.Def_VojtaConjecture_Arithmetic_TowerBounds_HasModulus
-- name    : VojtaConjecture_Arithmetic_TowerBounds_HasModulus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:12.639074+00:00
-- url     : https://prove2.me/theorems/ed3c67b7-b7c0-54b2-828e-24d6e5768f59
-- title:
--   Local height has a given modulus
-- statement:
--   A predicate saying local heights compared with the log of a local equation on each chart differ by at most $\log N$, whenever coordinates are controlled by $M$ and the point avoids the divisor.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:274

import Mathlib
import Definitions.hex_76.hex_fd.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place_bound
import Definitions.hex_78.hex_4b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas
import Definitions.hex_e7.hex_51.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_support
import Definitions.hex_ad.hex_8b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight
import Definitions.hex_ea.hex_fd.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Point_value

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
noncomputable section
namespace Arithmetic.TowerBounds
open NumberField Module Arithmetic.VojtaInequality.EffectiveForm Arithmetic.CompleteVarieties

def HasModulus {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s) (D : V.Divisor)
    (f : Fin (q + 1) → V.K) (l : V.LocalHeight) (M N : ℕ+) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F) (i : Fin (q + 1)),
    P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.support → (∀ j, w.norm (P.value (𝒜.t i j)) ≤ w.bound M) →
      |l F P w + Real.log (w.norm (P.value (f i)))| ≤ Real.log (w.bound N)


