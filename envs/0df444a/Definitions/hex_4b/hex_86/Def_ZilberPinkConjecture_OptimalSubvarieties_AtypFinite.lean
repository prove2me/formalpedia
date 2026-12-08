-- Prove2me | Definitions.hex_4b.hex_86.Def_ZilberPinkConjecture_OptimalSubvarieties_AtypFinite
-- name    : ZilberPinkConjecture_OptimalSubvarieties_AtypFinite
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:24.083727+00:00
-- url     : https://prove2.me/theorems/4b86d49b-d775-5231-8deb-1defa5b473f9
-- title:
--   Finiteness of atypical components, abstract
-- statement:
--   A predicate saying for each special set and subvariety inside it, the atypical components are contained in finitely many atypical ones.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:141

import Mathlib
import Definitions.hex_cd.hex_ab.Def_ZilberPinkConjecture_OptimalSubvarieties_Atypical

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

def AtypFinite : Prop :=
  ∀ S V, SpecialSet S → Common.OptimalSubvarieties.Subvariety X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical X 𝓕 SpecialSet S V Q) ∧ ∀ W, Atypical X 𝓕 SpecialSet S V W → ∃ Q ∈ 𝒬, W ⊆ Q


