-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.expFact_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:01:18.200725+00:00
-- url     : https://prove2.me/submissions/ccf55a97-6594-496d-a784-f37515deba7c

import Definitions.hex_5d.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestBlockForm
import Definitions.hex_44.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Kummer
import Theorems.hex_55.hex_0e.Thm_Formalism_MainNotions_ColumnSystems_Pf_multinomial_val
import Theorems.hex_ce.hex_98.Thm_Formalism_MainNotions_ColumnSystems_Pf_expFact_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {ι : Type*} [Fintype ι] {n : ℕ} (p : ℕ) (d : ι → ℕ) (μ : ι × Fin n →₀ ℕ)
    (hμ : ∀ x, multideg μ x = d x) :
    ∃ M : ℕ, M ≠ 0 ∧ expFact μ * M = ∏ x, (d x).factorial ∧
      M.factorization p ≤ ∑ x, (n - 1) * Nat.log p (d x) := by
  classical
  refine ⟨∏ x : ι, Nat.multinomial Finset.univ (fun c : Fin n => μ (x, c)), ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun x _ => (Nat.multinomial_pos _ _).ne'
  · rw [expFact_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Nat.multinomial_spec, ← hμ x]
    rfl
  · rw [Nat.factorization_prod fun x _ => (Nat.multinomial_pos _ _).ne', Finsupp.finset_sum_apply]
    refine Finset.sum_le_sum fun x _ => ?_
    have := multinomial_val p Finset.univ (fun c : Fin n => μ (x, c))
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [← hμ x]
    exact this
end Formalism.MainNotions.ColumnSystems.Pf
