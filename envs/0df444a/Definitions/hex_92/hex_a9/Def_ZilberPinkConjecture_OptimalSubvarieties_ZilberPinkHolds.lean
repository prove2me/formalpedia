-- Prove2me | Definitions.hex_92.hex_a9.Def_ZilberPinkConjecture_OptimalSubvarieties_ZilberPinkHolds
-- name    : ZilberPinkConjecture_OptimalSubvarieties_ZilberPinkHolds
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:22.944885+00:00
-- url     : https://prove2.me/theorems/92a9e3f5-95f5-5662-b6b3-7e526c7a6f22
-- title:
--   Zilber-Pink conditions in an abstract setting
-- statement:
--   A predicate stating basic regularity conditions on hulls, special sets and maximal chains, together with finiteness of optimal subvarieties and of atypical components.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:147

import Mathlib
import Definitions.hex_4d.hex_e7.Def_Common_OptimalSubvarieties_hull
import Definitions.hex_4b.hex_86.Def_ZilberPinkConjecture_OptimalSubvarieties_AtypFinite
import Definitions.hex_26.hex_8c.Def_ZilberPinkConjecture_OptimalSubvarieties_OptFinite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture
namespace OptimalSubvarieties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet : Set A → Prop)

def ZilberPinkHolds (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, Common.OptimalSubvarieties.Subvariety X 𝓕 (Common.OptimalSubvarieties.hull R {p})) ∧ (∀ W, Common.OptimalSubvarieties.Closed X 𝓕 W → Common.OptimalSubvarieties.hull R W = W) ∧
    (∀ S, SpecialSet S → Common.OptimalSubvarieties.Subvariety X 𝓕 S) ∧ IsGreatest (Common.OptimalSubvarieties.chains X 𝓕 X) N ∧
    ∀ W, Common.OptimalSubvarieties.Subvariety X 𝓕 W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S) ∧
  OptFinite X 𝓕 SpecialSet ∧ AtypFinite X 𝓕 SpecialSet


