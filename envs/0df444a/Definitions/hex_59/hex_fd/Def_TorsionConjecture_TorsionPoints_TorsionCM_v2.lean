-- Prove2me | Definitions.hex_59.hex_fd.Def_TorsionConjecture_TorsionPoints_TorsionCM_v2
-- name    : TorsionConjecture_TorsionPoints_TorsionCM_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:24.775581+00:00
-- url     : https://prove2.me/theorems/59fd5c0e-01e4-5d69-8b91-37b7406283b4
-- title:
--   Torsion points bounded over CM fixed field
-- statement:
--   A predicate: the torsion points fixed by automorphisms that fix all CM numbers number at most $X$, and the torsion points rational over $K$ also number at most $X$.
-- source:
--   alpo.ge/statements_only, TorsionConjecture.lean:70

import Mathlib
import Definitions.hex_09.hex_b9.Def_TorsionConjecture_TorsionPoints_IsCM_v2
import Definitions.hex_cc.hex_25.Def_TorsionConjecture_TorsionPoints_arithmeticAction_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace TorsionConjecture
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : Common.AbelianSetting.Ground} (X : ℕ) (A B : AbelianVariety K)

def TorsionCM : Prop :=
  {P : GeometricPoint A | IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ X ∧
    {P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X


