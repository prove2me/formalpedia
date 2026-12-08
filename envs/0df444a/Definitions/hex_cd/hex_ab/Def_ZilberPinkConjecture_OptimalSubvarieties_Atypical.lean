-- Prove2me | Definitions.hex_cd.hex_ab.Def_ZilberPinkConjecture_OptimalSubvarieties_Atypical
-- name    : ZilberPinkConjecture_OptimalSubvarieties_Atypical
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:25.504561+00:00
-- url     : https://prove2.me/theorems/cdab7c79-0f28-53da-ab37-11ba4353f142
-- title:
--   Atypical component in an abstract setting
-- statement:
--   A predicate saying $W$ is a maximal subvariety of $V\cap T$ for a special $T\subseteq S$ with dimension larger than the expected one.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:135

import Mathlib
import Definitions.hex_b2.hex_e2.Def_Common_OptimalSubvarieties_krullDimension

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

def Atypical (S V W : Set A) : Prop :=
  ∃ T, SpecialSet T ∧ T ⊆ S ∧ Maximal (fun Y => Common.OptimalSubvarieties.Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    Common.OptimalSubvarieties.krullDimension X 𝓕 V + Common.OptimalSubvarieties.krullDimension X 𝓕 T < Common.OptimalSubvarieties.krullDimension X 𝓕 W + Common.OptimalSubvarieties.krullDimension X 𝓕 S


