-- Prove2me | solution 1 for Noba2021.Bridges.distinctContactWithoutMeasurablePath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:19:42.639861+00:00
-- url     : https://prove2.me/submissions/fd9dada2-04e2-4504-b15e-d4b28a79a760

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ) (y : ℝ → ℝ) (a : ℝ)
    (ha : 0 < a) (hband : ∀ t, y t ∈ Icc 0 a)
    (hμneg : μ (Iio 0) = 0) (hνneg : ν (Iio 0) = 0)
    (hμ : μ {t | y t < a} = 0) (hν : ν {t | 0 < y t} = 0) :
    μ {t | 0 ≤ t ∧ y t = a}ᶜ = 0 ∧ ν {t | 0 ≤ t ∧ y t = 0}ᶜ = 0 ∧ μ ⟂ₘ ν := by
  let U := {t : ℝ | 0 ≤ t ∧ y t = a}
  let L := {t : ℝ | 0 ≤ t ∧ y t = 0}
  have hu : μ Uᶜ = 0 := by
    refine measure_mono_null (t := Iio 0 ∪ {t | y t < a}) ?_ (measure_union_null hμneg hμ)
    intro t ht
    by_cases h : t < 0
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_ne (hband t).2 (fun e => ht ⟨le_of_not_gt h,e⟩))
  have hl : ν Lᶜ = 0 := by
    refine measure_mono_null (t := Iio 0 ∪ {t | 0 < y t}) ?_ (measure_union_null hνneg hν)
    intro t ht
    by_cases h : t < 0
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_ne (hband t).1 (fun e => ht ⟨le_of_not_gt h,e.symm⟩))
  have hμL : μ L = 0 := by
    refine measure_mono_null (t := {t | y t < a}) ?_ hμ
    intro t ht
    change y t < a
    rw [ht.2]
    exact ha
  obtain ⟨L',hsub,hm,hμ'⟩ := exists_measurable_superset_of_null hμL
  exact ⟨hu,hl,L',hm,hμ',measure_mono_null (compl_subset_compl.mpr hsub) hl⟩
