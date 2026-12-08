-- Prove2me | solution 1 for Noba2018.Periodic.policy_paid_adapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:04:31.222754+00:00
-- url     : https://prove2.me/submissions/225f0350-12cd-4ead-a009-8ff91bb6fab3

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_5a.hex_e1.Thm_AvramDividend_Classical_avram_wave3_04_strongAdapted_leftContinuous_predictable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- The left-continuous adapted policy is progressive on every compact time interval,
so its observation-indexed cumulative payments are adapted. Completion of the source
filtration handles the single null set on which the version does not agree. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (x : ℝ) (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ)
    (ha : IsPolicy L x T a)
    (hstop : ∀ n t, MeasurableSet[𝓕 t] {ω | T n ω ≤ t}) :
    Adapted 𝓕 (paid T a) := by
  obtain ⟨_,_,v,hv,_,hLeft,_,hEq⟩ := ha
  have hvProg := (avram_wave3_04_strongAdapted_leftContinuous_predictable
    hv.stronglyAdapted hLeft).isStronglyProgressive
  intro t
  let c := fun n ω => min (T n ω) t
  have hc (n : ℕ) : Measurable[𝓕 t] (c n) := by
    refine measurable_of_Iic fun y => ?_
    by_cases h : t ≤ y
    · have he : c n ⁻¹' Iic y = univ := eq_univ_of_forall fun ω =>
        (min_le_right (T n ω) t).trans h
      rw [he]
      exact MeasurableSet.univ
    · have he : c n ⁻¹' Iic y = {ω | T n ω ≤ y} := by
        ext ω
        simp [c, min_le_iff, h]
      rw [he]
      exact 𝓕.mono (le_of_not_ge h) _ (hstop n y)
  let d := fun n ω => if T n ω ≤ t then v (c n ω) ω else 0
  have hd (n : ℕ) : Measurable[𝓕 t] (d n) := by
    refine Measurable.ite (hstop n t) ?_ measurable_const
    have hc' : Measurable[𝓕 t] (fun ω => (⟨c n ω,show c n ω ≤ t from min_le_right _ _⟩ : Iic t)) :=
      (hc n).subtype_mk
    exact (hvProg t).measurable.comp (hc'.prodMk measurable_id)
  let f := fun ω => ∑' n, d n ω
  have hf : Measurable[𝓕 t] f := by
    letI : MeasurableSpace Ω := 𝓕 t
    exact Measurable.tsum hd
  have hfa : paid T a t =ᵐ[P] f := by
    filter_upwards [hEq] with ω hω
    unfold paid f
    apply tsum_congr
    intro n
    by_cases htn : T n ω ≤ t
    · simp [d, c, htn, min_eq_left htn, hω n]
    · simp [d, htn]
  have hnull (A : Set Ω) (hA : A ⊆ {ω | paid T a t ω ≠ f ω}) : MeasurableSet[𝓕 t] A :=
    𝓕.mono bot_le _ (hL.2.2 _ (measure_mono_null hA (ae_iff.1 hfa)))
  intro s hs
  have h₁ : MeasurableSet[𝓕 t] (f ⁻¹' s \ paid T a t ⁻¹' s) :=
    hnull _ fun _ h he => h.2 (by simpa [he] using h.1)
  have h₂ : MeasurableSet[𝓕 t] (paid T a t ⁻¹' s \ f ⁻¹' s) :=
    hnull _ fun _ h he => h.2 (by simpa [he] using h.1)
  have he : paid T a t ⁻¹' s =
      (f ⁻¹' s \ (f ⁻¹' s \ paid T a t ⁻¹' s)) ∪ (paid T a t ⁻¹' s \ f ⁻¹' s) := by
    ext ω
    by_cases hf' : f ω ∈ s <;> by_cases hp : paid T a t ω ∈ s <;> simp [hf',hp]
  rw [he]
  exact ((hf hs).diff h₁).union h₂


