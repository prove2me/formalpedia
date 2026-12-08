-- Prove2me | Definitions.hex_ea.hex_94.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_RegularOn
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_RegularOn
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:04.004918+00:00
-- url     : https://prove2.me/theorems/ea948a26-4a83-59ec-939c-659004c6245d
-- title:
--   Differential form regular on a set
-- statement:
--   A predicate that a top differential form is a finite sum of terms $a_j$ times wedge products of differentials of elements $f_{ji}$, all coefficients and functions lying in a given subset.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:206

import Mathlib
import Definitions.hex_b3.hex_b3.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_InLogLattice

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

def RegularOn (R : Set K) (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (f : Fin n → Fin g → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • exteriorPower.ιMulti K g fun i => KaehlerDifferential.D L K (f j i)


