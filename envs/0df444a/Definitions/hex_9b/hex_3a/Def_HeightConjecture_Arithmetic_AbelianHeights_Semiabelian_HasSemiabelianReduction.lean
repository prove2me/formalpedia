-- Prove2me | Definitions.hex_9b.hex_3a.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_HasSemiabelianReduction
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_HasSemiabelianReduction
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:41.240317+00:00
-- url     : https://prove2.me/theorems/9b3a6c81-f96e-50c9-ab22-5e667f7353c1
-- title:
--   Semiabelian reduction of a smooth model
-- statement:
--   A predicate on a smooth model that holds when it carries a compatible group law and every base change to a residue field has a semiabelian open component.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:275

import Mathlib
import Definitions.hex_dd.hex_c5.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_HasSemiabelianComponent
import Definitions.hex_97.hex_04.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_IsLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Neron Module
variable {k : Type} [Field k]
variable {R : Type} [CommRing R] [Algebra R k] {A : AbelianVariety k}

def HasSemiabelianReduction (𝒩 : SmoothModel A R) : Prop := ∃ law : GrpObj (Over.mk 𝒩.hom), IsLaw 𝒩 law ∧
  ∀ (κ : Type) [Field κ] (e : R →+* κ), Function.Surjective e →
    HasSemiabelianComponent (baseChange e (.mk (Over.mk 𝒩.hom)))


