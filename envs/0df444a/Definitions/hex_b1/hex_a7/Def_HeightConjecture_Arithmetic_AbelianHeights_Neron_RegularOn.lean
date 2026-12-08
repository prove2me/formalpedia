-- Prove2me | Definitions.hex_b1.hex_a7.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_RegularOn
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Neron_RegularOn
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:50.99682+00:00
-- url     : https://prove2.me/theorems/b1a7cefe-7966-5040-87f4-7cb617950190
-- title:
--   Differential form regular on a set
-- statement:
--   A predicate saying that a top-degree differential form is a finite combination, with coefficients in a given set, of wedge products of differentials of elements of that set.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:153

import Mathlib
import Definitions.hex_31.hex_5b.Def_HeightConjecture_Arithmetic_AbelianHeights_TopFormModel_formIn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors
section Forms
variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

def RegularOn (R : Set K) (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (f : Fin n → Fin g → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • exteriorPower.ιMulti K g fun i => KaehlerDifferential.D L K (f j i)


