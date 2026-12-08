-- Prove2me | Definitions.hex_85.hex_e1.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:43.950981+00:00
-- url     : https://prove2.me/theorems/85e19ed2-e2b1-5ff5-8ac5-b413a4e28bb1
-- title:
--   Divisor on a variety
-- statement:
--   A structure giving a local equation at each point which agree up to units on small neighborhoods.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:141

import Mathlib
import Definitions.hex_86.hex_5b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_IsUnitAt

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

variable (V) in
structure Divisor where
  eqn : V.X → V.K
  locally : ∀ x, ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U, IsUnitAt y (eqn x / eqn y)


