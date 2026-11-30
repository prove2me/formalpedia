-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ph_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:57:14.332441+00:00
-- url     : https://prove2.me/submissions/7e32ffed-f0e1-46ae-98b6-cdab8d8524e8

import Definitions.hex_1f.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FiPmatEqFiOneSmulPmat
import Definitions.hex_24.hex_af.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SCoefGeTwoOfHc
import Theorems.hex_d2.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_sCoef_ge_one
import Theorems.hex_2f.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_sum_sCoef_Vi
import Theorems.hex_af.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_fi_upper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hlam : Antitone lam) (z : PCoord ε → ℂ)
    (h1 : rhoP z ≤ 1) : Ph lam (pmat z) ≤ Qf lam z := by
  rw [← sum_sCoef_Vi lam z, Ph]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i + 1 < n := by have := Finset.mem_range.mp hi; omega
  have hs := sCoef_ge_one hlam hi'
  exact mul_le_mul_of_nonneg_left (fi_upper z (by omega) h1) (by linarith)
end ReciprocityTheory.ChartRestriction.DS
