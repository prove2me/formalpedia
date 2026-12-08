-- Prove2me | Definitions.hex_38.hex_de.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_IsSemiabelian
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_IsSemiabelian
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:58.612264+00:00
-- url     : https://prove2.me/theorems/38de36c5-6ba8-522b-8908-adc602c91c82
-- title:
--   Semiabelian group scheme
-- statement:
--   A predicate on a group scheme $G$ over a field that holds when $G$ is an extension of an abelian variety by a torus, given by a torus map into $G$ and a surjection onto the abelian variety forming a pullback with the unit.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:263

import Mathlib
import Definitions.hex_90.hex_b1.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety
import Definitions.hex_4e.hex_9b.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_IsTorus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Module
variable {k : Type} [Field k]

def IsSemiabelian (G : GroupScheme k) : Prop := ∃ (T : GroupScheme k) (B : AbelianVariety k) (i : T ⟶ G)
  (π : G ⟶ .mk B.toOver), IsTorus T ∧ Surjective π.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) π.hom.hom η


