-- Prove2me | solution 1 for Noba2018.Periodic.scaled_paid_preserves_funded_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:40:26.611882+00:00
-- url     : https://prove2.me/submissions/0f76b0c7-8216-4ce5-8472-eda29a6690c9

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
import Theorems.hex_ff.hex_9f.Thm_Noba2018_Periodic_paid_path_geometry
import Theorems.hex_6a.hex_98.Thm_Noba2018_Periodic_paid_jump_at_epoch
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
private theorem paid_before_nonneg_le_paid
    {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) (ω : Ω)
    (hmono : StrictMono (fun n => T n ω)) (htop : Tendsto (fun n => T n ω) atTop atTop)
    (ha : ∀ n, 0 ≤ a n ω) (t : ℝ≥0) :
    0 ≤ paidBefore T a t ω ∧ paidBefore T a t ω ≤ paid T a t ω := by
  let k := count T t ω
  have hc := (count_path_geometry T ω hmono htop).1
  have hpre :
      paidBefore T a t ω = ∑ n ∈ Finset.range k, if T n ω < t then a n ω else 0 := by
    unfold paidBefore
    exact tsum_eq_sum fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr ((hc n t).mp h.le)))
  have hpost :
      paid T a t ω = ∑ n ∈ Finset.range k, if T n ω ≤ t then a n ω else 0 := by
    unfold paid
    exact tsum_eq_sum fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr ((hc n t).mp h)))
  rw [hpre,hpost]
  constructor
  · exact Finset.sum_nonneg fun n _ => by split <;> first | exact ha n | exact le_rfl
  · apply Finset.sum_le_sum
    intro n _
    by_cases hn : T n ω < t
    · simp [hn,hn.le]
    · rw [if_neg hn]
      split
      · exact ha n
      · exact le_rfl

/-- Discounting the cumulative strategy by a fixed fraction c<1 strictly
preserves the payoff time of every funded periodic payment, including ties
with the infimum of strictly negative controlled reserve. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) (ha : ∀ k, 0 ≤ a k ω)
    (hfund : 0 < a n ω) (hcap : a n ω ≤ max 0 (available L x T a n ω))
    (hAlive : (T n ω : ℝ≥0∞) ≤ ruin L x T a ω) :
    (T n ω : ℝ≥0∞) < ruinTime L x (fun t w => c * paidBefore T a t w) ω := by
  let t := T n ω
  let U := reserve L x T a
  let W := fun s : ℝ≥0 => x+L.X s ω-c*paid T a s ω
  let W' := fun s : ℝ≥0 => x+L.X s ω-c*paidBefore T a s ω
  have hClock := hT.2.2.1 ω
  have hPaid (s : ℝ≥0) := paid_before_nonneg_le_paid T a ω hClock.2.1 hClock.2.2 ha s
  have hle (s : ℝ≥0) : W s ≤ W' s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left (hPaid s).2 hc0) _
  have horig (s : ℝ≥0) : U s ω ≤ W' s := by
    change x+L.X s ω-paid T a s ω ≤ x+L.X s ω-c*paidBefore T a s ω
    have hc : c*paidBefore T a s ω ≤ paidBefore T a s ω := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1.le (hPaid s).1
    exact sub_le_sub_left (hc.trans (hPaid s).2) _
  have hA : a n ω ≤ available L x T a n ω := by
    have H := le_max_iff.mp hcap
    exact H.resolve_left (not_le_of_gt hfund)
  have hWt : 0 < W t := by
    have ha' := (hPaid t).1
    have hd := paid_jump_at_epoch T a ω hClock.2.1 n
    change paid T a t ω = paidBefore T a t ω + a n ω at hd
    change a n ω ≤ x+L.X t ω-paidBefore T a t ω at hA
    change 0 < x+L.X t ω-c*paid T a t ω
    rw [hd]
    nlinarith [mul_pos (sub_pos.mpr hc1) hfund, mul_nonneg (sub_nonneg.mpr hc1.le) ha']
  have hWr : ContinuousWithinAt W (Ici t) t :=
    (continuousWithinAt_const.add (L.rightCont ω t)).sub
      (continuousWithinAt_const.mul ((paid_path_geometry T a ω hClock.1 hClock.2.1 hClock.2.2).1 t))
  have hnb := (eventually_nhdsWithin_iff.1 (hWr.eventually (Ioi_mem_nhds hWt)))
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.1 hnb
  let b := t + Real.toNNReal ε
  have htb : t < b := lt_add_of_pos_right _ (Real.toNNReal_pos.2 hε)
  have hlocal (s : ℝ≥0) (hts : t ≤ s) (hs : s < b) : 0 < W s := by
    have hd : dist s t < ε := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.2 hts))]
      have hs' : (s : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.2 hs
      simp only [b,NNReal.coe_add,Real.coe_toNNReal _ hε.le] at hs'
      linarith
    exact he hd hts
  have hpos (s : ℝ≥0) (hs : s < b) : 0 ≤ W' s := by
    by_cases hst : s < t
    · have hnot : ¬ U s ω < 0 := by
        intro hneg
        have hle' : ruin L x T a ω ≤ (s : ℝ≥0∞) := (iInf_le _ s).trans (iInf_le _ hneg)
        exact (not_le_of_gt (ENNReal.coe_lt_coe.2 hst)) (hAlive.trans hle')
      exact (le_of_not_gt hnot).trans (horig s)
    · exact (hlocal s (le_of_not_gt hst) hs).le.trans (hle s)
  apply (ENNReal.coe_lt_coe.2 htb).trans_le
  unfold ruinTime
  refine le_iInf fun s => le_iInf fun hs => ENNReal.coe_le_coe.2 ?_
  exact le_of_not_gt (fun h => (not_lt_of_ge (hpos s h)) hs)
