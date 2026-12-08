-- Prove2me | Definitions.hex_05.hex_1e.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas_Size
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas_Size
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:26.342953+00:00
-- url     : https://prove2.me/theorems/051e7d7c-b81f-5b81-8100-606e60a8b8a5
-- title:
--   Size bound for an atlas
-- statement:
--   A predicate saying an atlas has few enough charts and coordinates, and each coordinate is algebraic over the base coordinates with size at most $g$.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:232

import Mathlib
import Definitions.hex_e5.hex_7f.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_AlgOfSize
import Definitions.hex_a8.hex_e4.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas_u03C4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open NumberField Module Arithmetic.VojtaInequality.EffectiveForm
namespace Variety
variable {k : Type} [Field k] [NumberField k] (V : Variety k)
variable {V} {q s : ℕ}

def Atlas.Size (𝒜 : V.Atlas q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, Common.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g 𝒜.τ (𝒜.t i j)


