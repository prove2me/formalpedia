-- Prove2me | Definitions.hex_d1.hex_61.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_DegreeBelow
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Neron_DegreeBelow
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:35.664676+00:00
-- url     : https://prove2.me/theorems/d16128bb-31f9-5bef-acbf-7d079f4c6fc0
-- title:
--   Form of degree below a height
-- statement:
--   A predicate saying that a set of elements of a number field is a fractional ideal whose degree, computed from its norm and archimedean norms of the model, is at most a given real $H$.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:196

import Mathlib
import Definitions.hex_80.hex_0b.Def_HeightConjecture_Arithmetic_AbelianHeights_TopFormModel_archSqNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors
variable {L : Type} [Field L]
variable [NumberField L]

def DegreeBelow {K L' : Type} [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} (m : TopFormModel L K g)
    (𝔞 : Set L') (H : ℝ) : Prop := ∃ I : FractionalIdeal (𝓞 L')⁰ L', I ≠ 0 ∧ (I : Set L') = 𝔞 ∧
  -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' +
    (∑ s : L →+* ℂ, Real.log (m.archSqNorm s).toReal / 2) / finrank ℚ L) ≤ H


