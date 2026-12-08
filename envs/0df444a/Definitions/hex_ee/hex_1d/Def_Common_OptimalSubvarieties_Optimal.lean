-- Prove2me | Definitions.hex_ee.hex_1d.Def_Common_OptimalSubvarieties_Optimal
-- name    : Common_OptimalSubvarieties_Optimal
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:47.750843+00:00
-- url     : https://prove2.me/theorems/ee1d580c-01d8-5058-b4d8-4fc9e3b28609
-- title:
--   Optimal subvariety in an abstract setting
-- statement:
--   A predicate saying $W$ is a subvariety of $V$ such that every strictly larger subvariety inside $V$ has strictly larger defect.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:132 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_44.hex_a8.Def_Common_OptimalSubvarieties_defect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace OptimalSubvarieties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet : Set A → Prop)

def Optimal (V W : Set A) : Prop := Subvariety X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → W' ⊆ V → defect X 𝓕 SpecialSet W < defect X 𝓕 SpecialSet W'


