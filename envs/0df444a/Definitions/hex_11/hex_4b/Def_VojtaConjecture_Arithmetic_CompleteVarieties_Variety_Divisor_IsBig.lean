-- Prove2me | Definitions.hex_11.hex_4b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsBig
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsBig
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:33.914257+00:00
-- url     : https://prove2.me/theorems/114bfd81-4fad-588c-a6cf-d074ede79557
-- title:
--   Big divisor
-- statement:
--   A predicate saying the dimension of the space of sections of the $m$-th power grows at least like $c\,m^{\dim V}$ for a positive constant $c$ along infinitely many $m$.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:156

import Mathlib
import Definitions.hex_d1.hex_b6.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsSection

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

def IsBig : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ m : ℕ in atTop, c * m ^ V.dim ≤ finrank k (Submodule.span k {f | D.IsSection m f})


