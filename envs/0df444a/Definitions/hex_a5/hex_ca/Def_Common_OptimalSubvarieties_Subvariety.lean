-- Prove2me | Definitions.hex_a5.hex_ca.Def_Common_OptimalSubvarieties_Subvariety
-- name    : Common_OptimalSubvarieties_Subvariety
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:52.486248+00:00
-- url     : https://prove2.me/theorems/a5ca4ad6-02c0-5e6a-992b-05a36c5523d3
-- title:
--   Subvariety in an abstract setting
-- statement:
--   A predicate saying a set is closed, nonempty, and irreducible with respect to the given family of functions.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:122 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_7b.hex_15.Def_Common_OptimalSubvarieties_Closed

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

def Subvariety (W : Set A) : Prop :=
  Closed X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed X 𝓕 Y → Closed X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z


