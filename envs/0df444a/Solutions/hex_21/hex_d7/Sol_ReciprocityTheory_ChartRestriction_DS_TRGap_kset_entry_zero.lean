-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.kset_entry_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:49:22.05865+00:00
-- url     : https://prove2.me/submissions/78ae5e86-e55e-4a8e-8796-284c5eeeb6d9

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) {i j : Fin n}
    (h : ε i ≠ ε j) : k i j = 0 := by
  have h1 := congrFun (congrFun hk.2 i) j
  simp only [Jm, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  have h2 : k i j * ((if ε j then (1 : ℂ) else -1) - (if ε i then 1 else -1)) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · exfalso
    clear h1 h2 hk
    revert h h3
    cases ε i <;> cases ε j <;> norm_num
end ReciprocityTheory.ChartRestriction.DS.TRGap
