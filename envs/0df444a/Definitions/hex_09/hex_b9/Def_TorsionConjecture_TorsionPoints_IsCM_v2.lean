-- Prove2me | Definitions.hex_09.hex_b9.Def_TorsionConjecture_TorsionPoints_IsCM_v2
-- name    : TorsionConjecture_TorsionPoints_IsCM_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:57.94369+00:00
-- url     : https://prove2.me/theorems/09b9aaeb-f77b-59a1-bf2a-da6ec0c57df4
-- title:
--   CM algebraic number
-- statement:
--   A predicate on an algebraic number $x$: some $y$ satisfies that every complex embedding of $y$ is the complex conjugate of the same embedding of $x$.
-- source:
--   alpo.ge/statements_only, TorsionConjecture.lean:68

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Common_AbelianSetting_Ground
import Definitions.hex_ce.hex_47.Def_TorsionConjecture_AbelianSetting_AbelianVariety_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace TorsionConjecture
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : Common.AbelianSetting.Ground} (X : ℕ) (A B : AbelianVariety K)

def IsCM (x : Common.AbelianSetting.Algebraic) : Prop := ∃ y, ∀ e : Common.AbelianSetting.Algebraic →+* ℂ, e y = starRingEnd ℂ (e x)


