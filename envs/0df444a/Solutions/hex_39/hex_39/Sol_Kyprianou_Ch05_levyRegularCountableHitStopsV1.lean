-- Prove2me | solution 1 for Kyprianou.Ch05.levyRegularCountableHitStopsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:22:03.100119+00:00
-- url     : https://prove2.me/submissions/31bd9b5b-d33d-4831-9cf4-24049b1b35a7

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_77.hex_d4.Thm_Kyprianou_Ch03_entranceAndHittingAreStoppingTimes
import Theorems.hex_1a.hex_b3.Thm_Kyprianou_Ch05_levyCountableHitClockV1
import Theorems.hex_8d.hex_46.Thm_Kyprianou_Ch05_positiveHitClockOfRightContinuousStartV1
import Theorems.hex_31.hex_c8.Thm_Kyprianou_Ch05_countableHitTailClockZeroV1
import Theorems.hex_c3.hex_00.Thm_Kyprianou_Ch05_regularTailFiniteStoppingApproxV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A regular countable set of nonzero levels has finite shrinking stops
which eventually hit members of successive tails, almost surely. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ) (hy : ∀ n, y n ≠ 0)
    (hreg : P {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {y n} w) = 0} = 1) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      (∀ n, IsStoppingTime F (τ n)) ∧
      (∀ n w, τ n w ≤ ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0)) ∧
      (∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
        ∃ j : ℕ, n ≤ j ∧ X ((τ n w).untopD 0) w = y j) := by
  let T (n : ℕ) := Kyprianou.Ch03.firstHittingTime X {y n}
  let E (n : ℕ) := Kyprianou.Ch03.firstEntranceTime X {y n}
  have hc (v : WithTop ℝ≥0) (hv : v ≠ ⊤) :
      v = ((v.untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
    induction v using WithTop.recTopCoe with
    | top => exact (hv rfl).elim
    | coe t => rfl
  have hsingle (n : ℕ) :=
    Kyprianou.Ch03.entranceAndHittingAreStoppingTimes P F X hX hF {y n}
      (Or.inr isClosed_singleton) (fun w => (E n w).untopD 0)
      (fun w => (T n w).untopD 0) (fun w hw => hc (E n w) (by simpa [E] using hw))
      (fun w hw => hc (T n w) (by simpa [T] using hw))
  have hT (n : ℕ) : IsStoppingTime F (T n) := (hsingle n).2.1
  have hhit : ∀ᵐ w ∂P, ∀ n, T n w ≠ ⊤ → X ((T n w).untopD 0) w = y n := by
    filter_upwards [ae_all_iff.2 (fun n => (hsingle n).2.2)] with w hw n hn
    simpa using (hw n).2 (by simpa [T] using hn)
  have hclock := Kyprianou.Ch05.levyCountableHitClockV1 P F X hX hF y
  have hB : MeasurableSet {w | (⨅ n : ℕ, T n w) = 0} := by
    have h := F.le 0 _ (hclock 0)
    convert h using 1
    ext w
    exact ⟨fun hw => le_of_eq hw, fun hw => le_antisymm hw bot_le⟩
  have hz : ∀ᵐ w ∂P, (⨅ n : ℕ, T n w) = 0 :=
    (ae_iff_measure_eq hB.nullMeasurableSet).2 (by simpa using hreg)
  have hpos : ∀ᵐ w ∂P, ∀ n, 0 < T n w := by
    filter_upwards [hX.cadlag_ae] with w hw n
    have hzero : X 0 w = 0 := by simp [hX.start_zero]
    have hne : X 0 w ≠ y n := by rw [hzero]; exact Ne.symm (hy n)
    have hcont := (hw 0).1
    have hu : Ici (0 : ℝ≥0) = univ := eq_univ_of_forall
      (fun t => (show 0 ≤ t from zero_le))
    rw [hu, continuousWithinAt_univ] at hcont
    have hev : ∀ᶠ t : ℝ≥0 in nhds 0, X t w ≠ y n :=
      hcont.tendsto (isOpen_compl_singleton.mem_nhds hne)
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp hev
    let r : ℝ≥0 := Real.toNNReal ε
    have hr : 0 < r := Real.toNNReal_pos.mpr hε
    change 0 < sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t | 0 < t ∧ X t w ∈ {y n}})
    refine lt_of_lt_of_le (show (0 : WithTop ℝ≥0) < (r : WithTop ℝ≥0) from
      WithTop.coe_lt_coe.mpr hr) (le_sInf ?_)
    rintro _ ⟨t, ht, rfl⟩
    apply WithTop.coe_le_coe.mpr
    by_contra hn
    have hlt : t < r := lt_of_not_ge hn
    have hd : dist t 0 < ε := by
      have he : (r : ℝ) = ε := Real.coe_toNNReal _ hε.le
      have hlt' : (t : ℝ) < r := by exact_mod_cast hlt
      simpa [NNReal.dist_eq, abs_of_nonneg (show 0 ≤ (t : ℝ) from t.2), he] using hlt'
    exact hε' hd (Set.mem_singleton_iff.mp ht.2)
  have htail (n : ℕ) : ∀ᵐ w ∂P, (⨅ j : ℕ, T (n+j) w) = 0 := by
    filter_upwards [hz, hpos] with w hw hp
    exact Kyprianou.Ch05.countableHitTailClockZeroV1 (fun j => T j w) hp hw n
  obtain ⟨τ, hτ, hbound, hval⟩ :=
    Kyprianou.Ch05.regularTailFiniteStoppingApproxV1 P F T hT htail
  refine ⟨τ, hτ, hbound, ?_⟩
  filter_upwards [hval, hhit] with w hw hh
  filter_upwards [hw] with n hn
  obtain ⟨j, hj, he⟩ := hn
  refine ⟨j, hj, ?_⟩
  have hf : τ n w ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (hbound n w)
  rw [he]
  exact hh j (he ▸ hf)
