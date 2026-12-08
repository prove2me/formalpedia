-- Prove2me | Definitions.hex_77.hex_4b.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_multipliers
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_multipliers
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:22.0449+00:00
-- url     : https://prove2.me/theorems/774b0327-d010-5911-98a3-f015bc6423cd
-- title:
--   Multipliers on a Neron model
-- statement:
--   The set of scalars $c$ such that $c\omega$ is regular at the local ring of every point of the model.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:189

import Mathlib
import Definitions.hex_df.hex_fc.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAlgebraFunctionField
import Definitions.hex_b1.hex_a7.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_RegularOn
import Definitions.hex_8a.hex_5e.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_localRing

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

def multipliers {g : ℕ} (ω : ⋀[A.functionField]^g Ω[A.functionField⁄L]) : Set L :=
  {c | ∀ z, RegularOn L (𝒩.localRing z) (algebraMap L A.functionField c • ω)}


