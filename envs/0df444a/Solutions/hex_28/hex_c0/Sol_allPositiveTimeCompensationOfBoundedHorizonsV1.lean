-- Prove2me | solution 1 for allPositiveTimeCompensationOfBoundedHorizonsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:02:20.592313+00:00
-- url     : https://prove2.me/submissions/84bbc9c3-5abb-4830-bbc2-b427819c0043

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (M : Ω → Measure (ℝ × E)) (Q : Measure (ℝ × E))
    (f : Ω → ℝ × E → ENNReal) (hf : ∀ w, Measurable (f w))
    (hM : ∀ n : ℕ, Measurable (fun w => ∫⁻ z in Ioc (0 : ℝ) (n : ℝ) ×ˢ univ, f w z ∂M w))
    (hQ : ∀ n : ℕ, Measurable (fun w => ∫⁻ z in Ioc (0 : ℝ) (n : ℝ) ×ˢ univ, f w z ∂Q))
    (hEq : ∀ n : ℕ, (∫⁻ w, ∫⁻ z in Ioc (0 : ℝ) (n : ℝ) ×ˢ univ, f w z ∂M w ∂P) =
        ∫⁻ w, ∫⁻ z in Ioc (0 : ℝ) (n : ℝ) ×ˢ univ, f w z ∂Q ∂P) :
    (∫⁻ w, ∫⁻ z in Ioi (0 : ℝ) ×ˢ univ, f w z ∂M w ∂P) =
      ∫⁻ w, ∫⁻ z in Ioi (0 : ℝ) ×ˢ univ, f w z ∂Q ∂P := by
  classical
  let W (n : ℕ) : Set (ℝ × E) := Ioc (0 : ℝ) (n : ℝ) ×ˢ univ
  let U : Set (ℝ × E) := Ioi (0 : ℝ) ×ˢ univ
  have hW : ∀ n, MeasurableSet (W n) := fun _ => measurableSet_Ioc.prod MeasurableSet.univ
  have hu : MeasurableSet U := measurableSet_Ioi.prod MeasurableSet.univ
  have hwMono : Monotone W := fun i j h z hz =>
    ⟨⟨hz.1.1, hz.1.2.trans (by exact_mod_cast h)⟩,hz.2⟩
  have base (m : Measure (ℝ × E)) (w : Ω) :
      ∫⁻ z in U, f w z ∂m = ⨆ n : ℕ, ∫⁻ z in W n, f w z ∂m := by
    simp_rw [← lintegral_indicator hu, ← lintegral_indicator (hW _)]
    have hpt (z : ℝ × E) : U.indicator (f w) z = ⨆ n : ℕ, (W n).indicator (f w) z := by
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz]
        apply le_antisymm
        · obtain ⟨n, hn⟩ := exists_nat_gt z.1
          have hz' : z ∈ W n := ⟨⟨hz.1,hn.le⟩,hz.2⟩
          exact le_iSup_of_le n (by rw [indicator_of_mem hz'])
        · exact iSup_le (fun n => indicator_le_self' (fun _ _ => zero_le) _)
      · have hzero (n : ℕ) : z ∉ W n := fun h => hz ⟨h.1.1,h.2⟩
        simp [indicator_of_notMem hz, indicator_of_notMem (hzero _)]
    simp_rw [hpt]
    apply lintegral_iSup (fun n => (hf w).indicator (hW n))
    exact fun i j hij z => indicator_le_indicator_of_subset (hwMono hij) (fun _ => zero_le) z
  have ho (m : Ω → Measure (ℝ × E))
      (hm : ∀ n, Measurable (fun w => ∫⁻ z in W n, f w z ∂m w)) :
      ∫⁻ w, (∫⁻ z in U, f w z ∂m w) ∂P =
        ⨆ n : ℕ, ∫⁻ w, (∫⁻ z in W n, f w z ∂m w) ∂P := by
    simp_rw [base]
    exact lintegral_iSup hm (fun _ _ hij _ => lintegral_mono' (Measure.restrict_mono_set _ (hwMono hij)) le_rfl)
  rw [ho M hM, ho (fun _ => Q) hQ]
  exact iSup_congr hEq

