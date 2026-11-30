-- Prove2me | solution 1 for ReciprocityTheory.AnForm.M.PLAux.sum_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:39:47.735853+00:00
-- url     : https://prove2.me/submissions/030ab80f-fb7b-461e-b506-0b1524756382

import Definitions.hex_a6.hex_40.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsCompatChartChart
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_d2.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MIntSumCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.M.PLAux
open MeasureTheory FinHolAtlas Filter Topology
open ReciprocityTheory.AnForm.A (hypInclAt densHypAt)
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
omit [TopologicalSpace X] [T2Space X] [CompactSpace X]
namespace ReciprocityTheory.AnForm.M.PLAux
theorem _root_.solution {r n : ℕ} (σ : Fin r → Option (Fin n)) (m : Fin r → ℕ) (Xs : Fin n → ℝ) :
    ∑ i, (((∑ k, if σ k = some i then m k else 0 : ℕ) : ℤ) : ℝ) * Xs i =
      ∑ k, (m k : ℝ) * ∑ i, (if σ k = some i then Xs i else 0) := by
  calc ∑ i, (((∑ k, if σ k = some i then m k else 0 : ℕ) : ℤ) : ℝ) * Xs i
      = ∑ i, ∑ k, (m k : ℝ) * (if σ k = some i then Xs i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
    _ = ∑ k, (m k : ℝ) * ∑ i, (if σ k = some i then Xs i else 0) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
end ReciprocityTheory.AnForm.M.PLAux
