-- Prove2me | Definitions.hex_af.hex_10.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_DegreeBelow
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_DegreeBelow
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:54:22.610044+00:00
-- url     : https://prove2.me/theorems/af1093bf-5a01-51ec-8504-7b553cef2fda
-- title:
--   Degree of a fractional ideal below a bound
-- statement:
--   A predicate that a subset of a number field is a nonzero fractional ideal whose negative normalized log norm, together with an archimedean correction from the model's form, is at most $H$.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:249

import Mathlib
import Definitions.hex_51.hex_02.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_relFaltingsHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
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


