-- Prove2me | Definitions.hex_ee.hex_5d.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsNormalCrossings
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsNormalCrossings
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:04.730751+00:00
-- url     : https://prove2.me/theorems/ee5d6e29-c77d-5f7e-8143-4026f774da40
-- title:
--   Divisor with normal crossings
-- statement:
--   A predicate saying a divisor has normal crossings: at every closed point its local equation lifts to a stalk element satisfying the normal-crossings condition.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:164

import Mathlib
import Definitions.hex_16.hex_19.Def_VojtaConjecture_Arithmetic_CompleteVarieties_HasNormalCrossings
import Definitions.hex_85.hex_e1.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor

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

def IsNormalCrossings : Prop := ∀ x : V.X, IsClosed ({x} : Set V.X) →
  ∃ h : V.X.presheaf.stalk x, algebraMap _ V.K h = D.eqn x ∧ HasNormalCrossings h


