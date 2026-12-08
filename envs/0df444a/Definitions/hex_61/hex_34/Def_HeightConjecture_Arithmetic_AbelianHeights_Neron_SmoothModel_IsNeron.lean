-- Prove2me | Definitions.hex_61.hex_34.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_IsNeron
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_IsNeron
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:38.200213+00:00
-- url     : https://prove2.me/theorems/61344521-d287-5af3-b20b-a50513a0575c
-- title:
--   Neron mapping property for a smooth model
-- statement:
--   A predicate stating the Neron mapping property: any generic-fibre morphism from the generic fibre of a smooth $R$-scheme extends uniquely to the model.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:181

import Mathlib
import Definitions.hex_5f.hex_5d.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors
variable {L : Type} [Field L]
namespace SmoothModel
variable {A : AbelianVariety L} {R : Type} [CommRing R] [Algebra R L] (𝒩 : SmoothModel A R)

def IsNeron : Prop := ∀ (Y Y' : Scheme.{0}) (y : Y ⟶ Spec (.of R)) (y' : Y' ⟶ Spec (.of L)) (j : Y' ⟶ Y),
  Smooth y → IsPullback j y' y (Spec.map (CommRingCat.ofHom (algebraMap R L))) →
    ∀ φ : Y' ⟶ A.toOver.left, φ ≫ A.toOver.hom = y' → ∃! f : Y ⟶ 𝒩.left, f ≫ 𝒩.hom = y ∧ j ≫ f = φ ≫ 𝒩.generic


