-- Prove2me | Definitions.hex_7b.hex_15.Def_Common_OptimalSubvarieties_Closed
-- name    : Common_OptimalSubvarieties_Closed
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:18.276432+00:00
-- url     : https://prove2.me/theorems/7b158f72-31a9-56d4-b0eb-5fd8b0500bb9
-- title:
--   Closed sets in an abstract setting
-- statement:
--   The closed subsets of an ambient set defined as zero loci within $X$ of subsets of a given family of functions.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:120 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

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

def Closed (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}


