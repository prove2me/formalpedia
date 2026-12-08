-- Prove2me | Definitions.hex_da.hex_58.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsDivisorOf
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsDivisorOf
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:10.844387+00:00
-- url     : https://prove2.me/theorems/da58dd13-6645-5a80-8fe7-940e51bebd29
-- title:
--   Divisor of a top differential form
-- statement:
--   A predicate saying a divisor is the divisor of a given nonzero top-degree differential form $\omega$ on the variety, matching regularity of $f\omega$ with regularity of $f$ times the divisor's local equation.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:159

import Mathlib
import Definitions.hex_85.hex_e1.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor
import Definitions.hex_70.hex_40.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_IsRegularFormAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter Arithmetic.VojtaInequality.SchemeSetting
namespace Variety
variable {k : Type} [Field k] (V : Variety k)
variable {V}
namespace Divisor
variable (D : V.Divisor)

def IsDivisorOf (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ω ≠ 0 ∧ ∀ x f, IsRegularFormAt x (f • ω) ↔ IsRegularAt x (f * D.eqn x)


