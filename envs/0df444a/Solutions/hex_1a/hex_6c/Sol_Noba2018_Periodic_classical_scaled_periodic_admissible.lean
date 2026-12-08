-- Prove2me | solution 1 for Noba2018.Periodic.classical_scaled_periodic_admissible
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:50:25.881066+00:00
-- url     : https://prove2.me/submissions/b83ff455-a3a4-4f9c-90f1-11b7a30085f8

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
import Theorems.hex_ff.hex_9f.Thm_Noba2018_Periodic_paid_path_geometry
import Theorems.hex_6a.hex_98.Thm_Noba2018_Periodic_paid_jump_at_epoch
import Theorems.hex_41.hex_98.Thm_Noba2018_Periodic_rightLimit_scaled_paid_before
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_4a.hex_78.Thm_AvramDividend_Classical_avram_wave3_04_stronglyAdapted_leftLim_of_exists_leftLimits
import Theorems.hex_ed.hex_80.Thm_AvramDividend_Classical_avram_wave3_04_leftLim_leftContinuous_of_exists_leftLimits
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

private theorem paid_general_left_limit {Ω : Type*} (T : ℕ → Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) (ω : Ω) (hmono : StrictMono (fun n => T n ω))
    (htop : Tendsto (fun n => T n ω) atTop atTop) (t : ℝ≥0) :
    Tendsto (fun s => paid T a s ω) (𝓝[<] t) (𝓝 (paidBefore T a t ω)) := by
  let k := count T t ω
  have hc := (count_path_geometry T ω hmono htop).1
  have hsum (s : ℝ≥0) (hst : s ≤ t) :
      paid T a s ω = ∑ n ∈ Finset.range k, if T n ω ≤ s then a n ω else 0 := by
    unfold paid
    exact tsum_eq_sum fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr ((hc n t).mp (h.trans hst))))
  have hpre :
      paidBefore T a t ω = ∑ n ∈ Finset.range k, if T n ω < t then a n ω else 0 := by
    unfold paidBefore
    exact tsum_eq_sum fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr ((hc n t).mp h.le)))
  have ht (n : ℕ) :
      Tendsto (fun s => if T n ω ≤ s then a n ω else 0) (𝓝[<] t)
        (𝓝 (if T n ω < t then a n ω else 0)) := by
    by_cases h : T n ω < t
    · rw [if_pos h]
      apply (tendsto_congr' ?_).2 tendsto_const_nhds
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs
      exact if_pos (show T n ω ≤ s from hs.le)
    · rw [if_neg h]
      apply (tendsto_congr' ?_).2 tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin (a := t) (s := Iio t)] with s hs
      exact if_neg (not_le_of_gt (hs.trans_le (le_of_not_gt h)))
  rw [hpre]
  apply (tendsto_congr' ?_).2 (tendsto_finset_sum _ (fun n _ => ht n))
  filter_upwards [self_mem_nhdsWithin (a := t) (s := Iio t)] with s hs
  exact hsum s hs.le

private theorem paid_before_eq_left_limit
    {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) (ω : Ω)
    (hzero : 0 < T 0 ω) (hmono : StrictMono (fun n => T n ω))
    (htop : Tendsto (fun n => T n ω) atTop atTop) (t : ℝ≥0) :
    paidBefore T a t ω = Function.leftLim (fun s => paid T a s ω) t := by
  by_cases ht : 0 < t
  · letI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    exact (leftLim_eq_of_tendsto (paid_general_left_limit T a ω hmono htop t)).symm
  · have h : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
    subst t
    rw [leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from isBot_bot)]
    have hp (n : ℕ) : 0 < T n ω := hzero.trans_le (hmono.monotone (Nat.zero_le n))
    simp only [paidBefore,paid,not_lt_zero,if_false,if_neg (not_le_of_gt (hp _)),tsum_zero]

/-- Scaled, left-continuous analogue of an actual periodic policy. The common
null-set patch is fixed at time zero and does not change any good sample path. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r x c : ℝ) (hx : 0 ≤ x) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (ha : IsPolicy L x T a) (hPaid : Adapted 𝓕 (paid T a)) :
    ∃ D : ℝ≥0 → Ω → ℝ, IsAdmissible L x D ∧ (∀ᵐ ω ∂P, ∀ t,
      D t ω = c*paidBefore T a t ω ∧ rightLimit D t ω = c*paid T a t ω) := by
  let G := {ω : Ω | ∀ n, 0 ≤ a n ω ∧ a n ω ≤ max 0 (available L x T a n ω)}
  let D := fun (t : ℝ≥0) (ω : Ω) => if ω ∈ G then c*paidBefore T a t ω else 0
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ha.2.1
  have hG (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    have H := (𝓕.mono bot_le _ (hL.2.2 (Gᶜ) (ae_iff.1 hGae)) : MeasurableSet[𝓕 t] Gᶜ)
    simpa only [compl_compl] using H.compl
  have hgeo (ω : Ω) := hT.2.2.1 ω
  have hpath (ω : Ω) := paid_path_geometry T a ω (hgeo ω).1 (hgeo ω).2.1 (hgeo ω).2.2
  have hel (ω : Ω) (t : ℝ≥0) :=
    paid_before_eq_left_limit T a ω (hgeo ω).1 (hgeo ω).2.1 (hgeo ω).2.2 t
  have hleft (ω : Ω) (t : ℝ≥0) (_ : 0 < t) :
      ∃ v, Tendsto (fun s => paid T a s ω) (𝓝[<] t) (𝓝 v) :=
    ⟨_,paid_general_left_limit T a ω (hgeo ω).2.1 (hgeo ω).2.2 t⟩
  have hLm := avram_wave3_04_stronglyAdapted_leftLim_of_exists_leftLimits (paid T a)
    hPaid.stronglyAdapted hleft
  have hRightGood (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) :
      rightLimit D t ω = c*paid T a t ω := by
    have H := rightLimit_scaled_paid_before T a ω (hgeo ω).2.1 (hgeo ω).2.2
      (fun n => (hω n).1) c hc0 t
    simpa only [D,rightLimit,if_pos hω] using H
  have hD₀ (ω : Ω) : D 0 ω = 0 := by
    simp [D,paidBefore]
  have hDmono (ω : Ω) : Monotone (D · ω) := by
    by_cases h : ω ∈ G
    · have hmon := (hpath ω).2.2 (fun n => (h n).1)
      intro s t hst
      simp only [D, if_pos h,hel]
      exact mul_le_mul_of_nonneg_left (hmon.leftLim hst) hc0
    · simp [D,h,Monotone]
  have hDL (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (D · ω) (Iic t) t := by
    by_cases h : ω ∈ G
    · simp only [D,if_pos h,hel]
      change ContinuousWithinAt ((fun _ : ℝ≥0 => c) * Function.leftLim (paid T a · ω)) (Iic t) t
      exact continuousWithinAt_const.mul
        (avram_wave3_04_leftLim_leftContinuous_of_exists_leftLimits (paid T a · ω) (hleft ω) t)
    · simp [D,h,continuousWithinAt_const]
  have hDAd : Adapted 𝓕 D := by
    intro t
    have H : Measurable[𝓕 t] (fun ω => c*Function.leftLim (paid T a · ω) t) :=
      measurable_const.mul (hLm t).measurable
    simp only [D,hel]
    exact Measurable.ite (p := fun ω => ω ∈ G) (hG t) H measurable_const
  refine ⟨D,⟨⟨hD₀,hDmono,hDL,hDAd⟩,?_⟩,?_⟩
  · intro ω t ht
    have hnn : 0 ≤ riskProcess L x D t ω := by
      rcases ht with ht|ht
      · subst t
        simpa [riskProcess,L.X_zero,hD₀] using hx
      · apply le_of_not_gt
        intro hneg
        exact (not_le_of_gt ht) ((iInf_le _ t).trans (iInf_le _ hneg))
    by_cases hω : ω ∈ G
    · rw [hRightGood ω hω]
      have hD' : D t ω = c*paidBefore T a t ω := if_pos hω
      rw [hD']
      by_cases hobs : ∃ n, t = T n ω
      · obtain ⟨n,rfl⟩ := hobs
        rw [paid_jump_at_epoch T a ω (hgeo ω).2.1 n]
        ring_nf
        have hcap := (hω n).2
        by_cases hab : 0 ≤ available L x T a n ω
        · rw [max_eq_right hab] at hcap
          have hpre := (paid_before_nonneg_le_paid T a ω (hgeo ω).2.1 (hgeo ω).2.2
            (fun k => (hω k).1) (T n ω)).1
          have H₁ : c*a n ω ≤ a n ω := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (hω n).1
          have H₂ : c*paidBefore T a (T n ω) ω ≤ paidBefore T a (T n ω) ω := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hpre
          have hbound : available L x T a n ω ≤ riskProcess L x D (T n ω) ω := by
            unfold available riskProcess
            rw [hD']
            exact sub_le_sub_left H₂ _
          exact H₁.trans (hcap.trans hbound)
        · rw [max_eq_left (le_of_not_ge hab)] at hcap
          simp [le_antisymm hcap (hω n).1,hnn]
      · have he : paid T a t ω = paidBefore T a t ω := by
          apply tsum_congr
          intro n
          by_cases h : T n ω ≤ t
          · have hh : T n ω < t := h.lt_of_ne (fun h => hobs ⟨n,h.symm⟩)
            simp [h,hh]
          · rw [if_neg h, if_neg (fun hl => h hl.le)]
        simpa [he] using hnn
    · simpa [rightLimit,D,hω] using hnn
  · filter_upwards [hGae] with ω hω
    exact fun t => ⟨if_pos hω,hRightGood ω hω t⟩
