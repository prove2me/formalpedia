-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.oppCount_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:00:25.496267+00:00
-- url     : https://prove2.me/submissions/fc1e5a2e-abe6-4aeb-8afb-86227ee21fd3

import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
import Definitions.hex_68.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) {a b : Fin n} (hab : ε a ≠ ε b) :
    (oppCount ε a : ℝ) + oppCount ε b = n := by
  have key : oppCount ε a + oppCount ε b = n := by
    unfold oppCount
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have hc : ∀ c : Fin n, ((if ε c ≠ ε a then 1 else 0) + (if ε c ≠ ε b then 1 else 0) : ℕ) = 1 := by
      intro c
      revert hab
      cases ε a <;> cases ε b <;> cases ε c <;> simp
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  exact_mod_cast key
end ReciprocityTheory.ChartRestriction.DS
