-- Prove2me | Definitions.hex_0d.hex_fe.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_multipliers
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_multipliers
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:07.866603+00:00
-- url     : https://prove2.me/theorems/0dfe32ce-f828-54b9-8b1c-f905255b4a9d
-- title:
--   Multipliers of a top form on a smooth model
-- statement:
--   The set of field elements $c$ such that $c$ times the given top form is regular at the local ring of every point of the smooth model.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:242

import Mathlib
import Definitions.hex_16.hex_dd.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAlgebraFunctionField
import Definitions.hex_ea.hex_94.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_RegularOn
import Definitions.hex_a2.hex_9f.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_localRing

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

def multipliers {g : ℕ} (ω : ⋀[A.functionField]^g Ω[A.functionField⁄L]) : Set L :=
  {c | ∀ z, RegularOn L (𝒩.localRing z) (algebraMap L A.functionField c • ω)}


