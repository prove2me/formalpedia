-- Prove2me | Definitions.hex_a8.hex_e4.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas_u03C4
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas_u03C4
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:17.065394+00:00
-- url     : https://prove2.me/theorems/a8e4acd3-bea5-518a-9c85-bd3597ea5e37
-- title:
--   Base coordinates of an atlas
-- statement:
--   The tuple of algebraically independent coordinates picked out of the first chart of an atlas.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:230

import Mathlib
import Definitions.hex_78.hex_4b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas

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

def Atlas.τ (𝒜 : V.Atlas q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base


