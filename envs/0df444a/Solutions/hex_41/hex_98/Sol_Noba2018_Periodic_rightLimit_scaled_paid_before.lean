-- Prove2me | solution 1 for Noba2018.Periodic.rightLimit_scaled_paid_before
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:21:09.944739+00:00
-- url     : https://prove2.me/submissions/ef3466bc-1c32-4f5f-9539-3b9d1b0c5a8c

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
/-- The genuine right jump of the classical left-continuous analogue is the
gap between the original through and before cumulative cash sums. -/
theorem solution
    {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) (ω : Ω)
    (hmono : StrictMono (fun n => T n ω)) (htop : Tendsto (fun n => T n ω) atTop atTop)
    (ha : ∀ n, 0 ≤ a n ω) (c : ℝ) (hc : 0 ≤ c) (t : ℝ≥0) :
    rightLimit (fun s η => c*paidBefore T a s η) t ω = c*paid T a t ω := by
  let k := count T t ω
  have H := (count_path_geometry T ω hmono htop).1
  have htk : t < T k ω := lt_of_not_ge (fun h => (Nat.lt_irrefl k) ((H k t).1 h))
  have hl (s : ℝ≥0) (hs : t < s) : paid T a t ω ≤ paidBefore T a s ω := by
    let j := count T s ω
    have hu : paid T a t ω = ∑ n ∈ Finset.range j, if T n ω ≤ t then a n ω else 0 := by
      unfold paid
      exact tsum_eq_sum fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr ((H n s).mp (h.trans hs.le))))
    have hv : paidBefore T a s ω = ∑ n ∈ Finset.range j, if T n ω < s then a n ω else 0 := by
      unfold paidBefore
      exact tsum_eq_sum fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr ((H n s).mp h.le)))
    rw [hu,hv]
    apply Finset.sum_le_sum
    intro n _
    by_cases hn : T n ω ≤ t
    · simp [hn,hn.trans_lt hs]
    · rw [if_neg hn]
      split
      · exact ha n
      · exact le_rfl
  have he : paidBefore T a (T k ω) ω = paid T a t ω := by
    apply tsum_congr
    intro n
    simp only [hmono.lt_iff_lt, H n t, k]
  have hb : BddBelow (Set.range fun s : Ioi t => c*paidBefore T a s ω) := by
    refine ⟨c*paid T a t ω,?_⟩
    rintro _ ⟨s,rfl⟩
    exact mul_le_mul_of_nonneg_left (hl s s.2) hc
  change (⨅ s : Ioi t, c*paidBefore T a s ω) = c*paid T a t ω
  apply le_antisymm
  · have H' := ciInf_le hb ⟨T k ω,htk⟩
    simpa only [he] using H'
  · letI : Nonempty (Ioi t) := ⟨⟨T k ω,htk⟩⟩
    exact le_ciInf fun s => mul_le_mul_of_nonneg_left (hl s s.2) hc
