-- Prove2me | solution 1 for GlobalTheory.Harm.colDerM_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:26:37.682582+00:00
-- url     : https://prove2.me/submissions/792d7b99-4746-4216-8288-ad29015fc0c4

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
import Theorems.hex_d3.hex_d3.Thm_GlobalTheory_Harm_colDerM_X_xVar
import Theorems.hex_4a.hex_34.Thm_GlobalTheory_Harm_colDerM_X_yVar
import Theorems.hex_9c.hex_6f.Thm_GlobalTheory_Harm_colDer_X_xVar
import Theorems.hex_69.hex_5f.Thm_GlobalTheory_Harm_colDer_X_yVar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (k l : κ) :
    colDerM (p := p) (q := q) t (single l k (1 : R)) = colDer R p q t k l := by
  refine MvPolynomial.derivation_ext fun ⟨t', r, j⟩ => ?_
  rcases r with a | b
  · rw [colDerM_X_xVar, colDer_X_xVar]
    by_cases ht : t' = t
    · by_cases hj : j = l
      · subst hj; rw [if_pos ht, if_pos ⟨ht, rfl⟩, ← xForm_single]
        congr 1; ext i; simp [single_apply, Pi.single_apply, eq_comm]
      · rw [if_pos ht, if_neg (fun h => hj h.2)]
        have : (single l k (1 : R)) j = 0 := by ext i; simp [single_apply, Ne.symm hj, hj]
        rw [this, map_zero]
    · rw [if_neg ht, if_neg (fun h => ht h.1)]
  · rw [colDerM_X_yVar, colDer_X_yVar]
    by_cases ht : t' = t
    · by_cases hj : j = k
      · subst hj; rw [if_pos ht, if_pos ⟨ht, rfl⟩, ← yForm_single]
        congr 2; ext i; simp [single_apply, Pi.single_apply, eq_comm]
      · rw [if_pos ht, if_neg (fun h => hj h.2)]
        have : (fun r => single l k (1 : R) r j) = 0 := by ext i; simp [single_apply, hj, Ne.symm hj]
        rw [this, map_zero, neg_zero]
    · rw [if_neg ht, if_neg (fun h => ht h.1)]
end GlobalTheory.Harm
