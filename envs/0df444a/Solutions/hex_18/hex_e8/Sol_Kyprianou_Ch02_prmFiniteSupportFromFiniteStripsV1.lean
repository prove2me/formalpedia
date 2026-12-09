-- Prove2me | solution 1 for Kyprianou.Ch02.prmFiniteSupportFromFiniteStripsV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T05:25:46.159208+00:00
-- url     : https://prove2.me/submissions/a6ed37de-8c8d-4410-a64b-6e24b5472e5f

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_c9.hex_99.Thm_LevyStochCalc_Poisson_ae_isIntegerValued_restrict_kls
import Theorems.hex_41.hex_f6.Thm_Kyprianou_Ch02_integerValuedFiniteSupportV1
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B) (hfinite : ν B < ⊤)
    (hCount : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ k : ℕ,
      N.N ω (Set.Ico (n : ℝ) (n + 1) ×ˢ B) = k) :
    ∀ᵐ ω ∂P, ∀ T : ℕ, ∃ s : Finset (ℝ × ℝ),
      N.N ω ((Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B) \ (s : Set (ℝ × ℝ))) = 0 := by
  -- The reference intensity of the window `(0, T] × B` is `T * ν B`, hence finite:
  -- `volume.restrict (Ici 0)` gives the window its time-length `T`, and `ν B < ⊤`.
  have hRfin : ∀ T : ℕ,
      LevyStochCalc.Poisson.referenceIntensity ν (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B) ≠ ⊤ := by
    intro T
    rw [LevyStochCalc.Poisson.referenceIntensity, Measure.prod_prod]
    apply ENNReal.mul_ne_top _ hfinite.ne
    rw [Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (fun x hx => hx.1.le), Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  -- One common full-measure event on which every window restriction is integer-valued
  -- (donor `c99946cc`, applied to each window; countable intersection over `T`).
  have hgood : ∀ᵐ ω ∂P, ∀ T : ℕ,
      LevyStochCalc.Probability.IsIntegerValued
        ((N.N ω).restrict (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B)) := by
    rw [ae_all_iff]
    intro T
    exact LevyStochCalc.Poisson.ae_isIntegerValued_restrict_kls N
      (measurableSet_Ioc.prod hB) (hRfin T)
  filter_upwards [hgood] with ω hω
  intro T
  -- An integer-valued measure on the countably separated space `ℝ × ℝ` is carried by a
  -- finite set of atoms (Proved `41f6eb25`); the window minus that set has measure zero.
  obtain ⟨s, hs⟩ := Kyprianou.Ch02.integerValuedFiniteSupportV1
    ((N.N ω).restrict (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B)) (hω T)
  refine ⟨s, ?_⟩
  have h0 : ((N.N ω).restrict (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B)) (s : Set (ℝ × ℝ))ᶜ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hs] with a ha
    simpa using ha
  rw [Measure.restrict_apply (Finset.measurableSet s).compl, Set.inter_comm,
    ← Set.diff_eq] at h0
  exact h0
