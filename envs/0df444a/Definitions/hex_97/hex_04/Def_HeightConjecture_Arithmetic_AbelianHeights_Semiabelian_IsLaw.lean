-- Prove2me | Definitions.hex_97.hex_04.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_IsLaw
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_IsLaw
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:34.972248+00:00
-- url     : https://prove2.me/theorems/97047580-5a1a-5349-9838-9d5d061dd662
-- title:
--   Group law on a smooth model
-- statement:
--   A predicate saying that a given group structure on a smooth model is compatible with the generic abelian variety, via a group homomorphism from the abelian variety to the base change of the model.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:271

import Mathlib
import Definitions.hex_5f.hex_5d.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel
import Definitions.hex_94.hex_6a.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_baseChange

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

def IsLaw (𝒩 : SmoothModel A R) (_ : GrpObj (Over.mk 𝒩.hom)) : Prop :=
  ∃ φ : Grp.mk A.toOver ⟶ baseChange (algebraMap R k) (.mk (Over.mk 𝒩.hom)),
    φ.hom.hom.left ≫ pullback.fst _ _ = 𝒩.generic


