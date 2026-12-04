-- Prove2me | solution 1 for runningSupremumSubgroupForcesPositionSubgroupFromUnboundedRestartsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:46:41.46817+00:00
-- url     : https://prove2.me/submissions/b6c0753a-dc15-45e0-bca7-b43f8728679f

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (G : AddSubgroup ℝ) (hG : MeasurableSet (G : Set ℝ))
    (A B : Ω → ℝ) (Y : ℕ → Ω → ℝ)
    (hInd : ∀ n, IndepFun (fun w => (A w,B w)) (Y n) P)
    (hYo : ∀ R : ℝ, ∃ n, 0 < P {w | R < Y n w})
    (hGood : ∀ n, ∀ᵐ w ∂P, Y n w ∈ G ∧ max (A w) (B w + Y n w) ∈ G) :
    ∀ᵐ w ∂P, B w ∈ G := by
  let D (k : ℕ) : Set (ℝ × ℝ) := {z | z.2 ∉ G ∧ z.1-z.2 ≤ (k:ℝ)}
  let f (w : Ω) := (A w,B w)
  have hD (k : ℕ) : MeasurableSet (D k) :=
    (measurable_snd hG).compl.inter (measurableSet_le (measurable_fst.sub measurable_snd) measurable_const)
  have hBad (k : ℕ) : P (f ⁻¹' D k) = 0 := by
    obtain ⟨n,hn⟩ := hYo (k:ℝ)
    have hE : P (f ⁻¹' D k ∩ Y n ⁻¹' Ioi (k:ℝ)) = 0 := by
      have hh : ∀ᵐ w ∂P, w ∉ f ⁻¹' D k ∩ Y n ⁻¹' Ioi (k:ℝ) := by
        filter_upwards [hGood n] with w hw
        rintro ⟨⟨hb,hc⟩,hd⟩
        have hl : A w ≤ B w + Y n w := by
          have hc' : A w - B w ≤ (k:ℝ) := hc
          have hd' : (k:ℝ) < Y n w := hd
          linarith
        rw [max_eq_right hl] at hw
        apply hb
        simpa only [add_sub_cancel_right] using G.sub_mem hw.2 hw.1
      simpa only [not_not,Set.setOf_mem_eq] using ae_iff.mp hh
    rw [(hInd n).measure_inter_preimage_eq_mul (D k) (Ioi (k:ℝ)) (hD k) measurableSet_Ioi] at hE
    exact (mul_eq_zero.mp hE).resolve_right (fun h => hn.ne' h)
  have hAE (k : ℕ) : ∀ᵐ w ∂P, w ∉ f ⁻¹' D k :=
    ae_iff.mpr (by simpa only [not_not,Set.setOf_mem_eq] using hBad k)
  filter_upwards [ae_all_iff.mpr hAE] with w hw
  by_contra hb
  obtain ⟨k,hk⟩ := exists_nat_ge (A w - B w)
  exact hw k ⟨hb,hk⟩
