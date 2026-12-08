-- Prove2me | Definitions.hex_70.hex_40.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_IsRegularFormAt
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_IsRegularFormAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:41.445574+00:00
-- url     : https://prove2.me/theorems/70405593-202a-543a-a93e-1689d523f13d
-- title:
--   Regular differential form at a point
-- statement:
--   A predicate saying a top-degree form is a finite sum of regular function multiples of wedges of regular functions' differentials at the point.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:137

import Mathlib
import Definitions.hex_e0.hex_ee.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_wedge
import Definitions.hex_6c.hex_2d.Def_VojtaConjecture_Arithmetic_VojtaInequality_SchemeSetting_IsRegularAt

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

def IsRegularFormAt (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.K) (z : Fin T → Fin V.dim → V.K), (∀ a, IsRegularAt x (c a)) ∧
    (∀ a i, IsRegularAt x (z a i)) ∧ ω = ∑ a, c a • wedge (z a)


