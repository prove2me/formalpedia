-- Prove2me | Definitions.hex_8a.hex_5e.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_localRing
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_localRing
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:48.887534+00:00
-- url     : https://prove2.me/theorems/8a5e0959-94a3-5c20-82b9-cea8368fa7e6
-- title:
--   Local ring of a smooth model at a point
-- statement:
--   The set of elements of the function field that come from sections of the model's structure sheaf on a neighborhood of a given point.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:185

import Mathlib
import Definitions.hex_b1.hex_88.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_functionField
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

def localRing (z : 𝒩.left) : Set A.functionField :=
  {x | ∃ (U : 𝒩.left.Opens) (_ : z ∈ U) (_ : Nonempty (𝒩.generic ⁻¹ᵁ U)) (s : Γ(𝒩.left, U)),
    x = A.toOver.left.germToFunctionField (𝒩.generic ⁻¹ᵁ U) (𝒩.generic.app U s)}


