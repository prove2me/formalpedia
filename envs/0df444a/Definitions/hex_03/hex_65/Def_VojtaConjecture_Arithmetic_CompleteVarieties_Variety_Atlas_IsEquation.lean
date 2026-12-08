-- Prove2me | Definitions.hex_03.hex_65.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas_IsEquation
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas_IsEquation
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:33.16237+00:00
-- url     : https://prove2.me/theorems/03653a27-d60e-5b66-974c-7477fc427c02
-- title:
--   Equation of a divisor on an atlas chart
-- statement:
--   A predicate saying a function is a local equation of a divisor on a given chart of an atlas and has algebraic size at most $g$ over the base coordinates.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:234

import Mathlib
import Definitions.hex_e5.hex_7f.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_AlgOfSize
import Definitions.hex_a8.hex_e4.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas_u03C4
import Definitions.hex_95.hex_86.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsEquationOn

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

def Atlas.IsEquation (𝒜 : V.Atlas q s) (g : ℕ) (D : V.Divisor) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.IsEquationOn (𝒜.U i) f ∧ Common.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g 𝒜.τ f


