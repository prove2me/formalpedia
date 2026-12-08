-- Prove2me | Definitions.hex_dd.hex_c5.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_HasSemiabelianComponent
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_HasSemiabelianComponent
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:04.236888+00:00
-- url     : https://prove2.me/theorems/ddc5572d-cbfd-5563-a9a2-d0c539ab9223
-- title:
--   Has a semiabelian open component
-- statement:
--   A predicate on a group scheme that holds when there is an open immersion into it from a semiabelian group scheme.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:266

import Mathlib
import Definitions.hex_38.hex_de.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_IsSemiabelian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Module
variable {k : Type} [Field k]

def HasSemiabelianComponent (G : GroupScheme k) : Prop :=
  ∃ (G₀ : GroupScheme k) (j : G₀ ⟶ G), IsOpenImmersion j.hom.hom.left ∧ IsSemiabelian G₀


