-- Prove2me | Definitions.hex_a2.hex_9f.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_localRing
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_localRing
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:52.891718+00:00
-- url     : https://prove2.me/theorems/a29feea0-a3e8-5a55-8823-2c1975c4adbc
-- title:
--   Local ring of a smooth model at a point
-- statement:
--   The set of elements of the function field that come from sections of the model's structure sheaf on a neighborhood of a given point.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:238

import Mathlib
import Definitions.hex_99.hex_2b.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_functionField
import Definitions.hex_dd.hex_fd.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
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


