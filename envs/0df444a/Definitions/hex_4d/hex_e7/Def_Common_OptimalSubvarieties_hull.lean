-- Prove2me | Definitions.hex_4d.hex_e7.Def_Common_OptimalSubvarieties_hull
-- name    : Common_OptimalSubvarieties_hull
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:11.77049+00:00
-- url     : https://prove2.me/theorems/4de74e9c-b7ef-5639-8c0b-28d10033de2a
-- title:
--   Hull of a set under a relation
-- statement:
--   The set of points related by a given relation to some point of a given set.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:145 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib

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

def hull (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}


