-- Prove2me | Definitions.hex_b3.hex_b3.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_InLogLattice
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_InLogLattice
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:48.511882+00:00
-- url     : https://prove2.me/theorems/b3b300b3-3f9a-5876-b14a-9b8e8f4ebcf3
-- title:
--   Log lattice membership of a differential form
-- statement:
--   A predicate that a top differential form is $c$ times a finite sum of terms $a_j$ in a valuation subring times wedge products of logarithmic differentials $du/u$ of units.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:53

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open NumberField Height Module IsDedekindDomain MvPolynomial
variable {g : ℕ}

def InLogLattice {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] (O : ValuationSubring K')
    (c : K')
    (ω : ⋀[K']^g Ω[K'⁄L']) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K') (u : Fin n → Fin g → K'ˣ), (∀ j, a j ∈ O) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K' g
      (fun i => ((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i))


