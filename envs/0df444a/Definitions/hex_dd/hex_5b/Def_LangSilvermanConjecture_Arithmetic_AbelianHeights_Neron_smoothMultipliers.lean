-- Prove2me | Definitions.hex_dd.hex_5b.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_smoothMultipliers
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_smoothMultipliers
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:31.782865+00:00
-- url     : https://prove2.me/theorems/dd5baed5-369f-547c-8680-e5d5bcea6faf
-- title:
--   Smooth multipliers of a top form
-- statement:
--   The set of field elements $c$ such that $c$ times the form is regular at every smooth place whose valuation ring contains the image of a given ring.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:213

import Mathlib
import Definitions.hex_b2.hex_cb.Def_Common_Arithmetic_AbelianHeights_Neron_IsSmoothPlace
import Definitions.hex_ea.hex_94.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_RegularOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors
section Forms
variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

def smoothMultipliers (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O, Common.Arithmetic.AbelianHeights.Neron.IsSmoothPlace L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
    RegularOn L O (algebraMap L K c • ω)}


