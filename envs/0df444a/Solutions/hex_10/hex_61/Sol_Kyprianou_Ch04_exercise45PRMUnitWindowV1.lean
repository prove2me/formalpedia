-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45PRMUnitWindowV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:38:29.525252+00:00
-- url     : https://prove2.me/submissions/ff9cae85-4324-4a14-8342-39ff8df28d8a

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Theorems.hex_bc.hex_ee.Thm_Kyprianou_Ch02_prmFiniteWindowDiracLawV1
import Theorems.hex_f3.hex_bf.Thm_Kyprianou_Ch02_prmFiniteRegionAllMeasurableCountNatV1
import Theorems.hex_60.hex_b5.Thm_Kyprianou_Ch02_prmFiniteMarkTimeRectIntensityFiniteV1
import Theorems.hex_30.hex_78.Thm_Kyprianou_Ch02_prmFiniteMarkTimeFibresAtMostOneV1
import Theorems.hex_cd.hex_ad.Thm_Kyprianou_Ch04_exercise45FiniteSimpleAtomMeasureV1
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- Finite Poisson windows consist of simple unit atoms. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B) (hfin : ν B < ⊤) (H : ℕ) :
    ∀ᵐ w ∂P, ∃ F : Finset (ℝ × ℝ),
      (N.N w).restrict (Ioc (0:ℝ) (H:ℝ) ×ˢ B) = ∑ p ∈ F, Measure.dirac p ∧
      (∀ p, p ∈ F ↔ p ∈ Ioc (0:ℝ) (H:ℝ) ×ˢ B ∧ N.N w {p} = 1) ∧
      (∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q) := by
  let R := Ioc (0:ℝ) (H:ℝ) ×ˢ B
  have hR : MeasurableSet R := measurableSet_Ioc.prod hB
  have hrfin : referenceIntensity ν R ≠ ⊤ := by
    simpa [R] using Kyprianou.Ch02.prmFiniteMarkTimeRectIntensityFiniteV1 ν B hB hfin
      0 (H:NNReal)
  filter_upwards [Kyprianou.Ch02.prmFiniteWindowDiracLawV1 P ν N B hB hfin,
    Kyprianou.Ch02.prmFiniteRegionAllMeasurableCountNatV1 P ν N R hR hrfin,
    Kyprianou.Ch02.prmFiniteMarkTimeFibresAtMostOneV1 P ν N B hB hfin (H:NNReal)]
    with w hw hnat htime
  let μ := (N.N w).restrict R
  obtain ⟨S,hS⟩ := hw H
  have hNat (p : ℝ × ℝ) : ∃ n : ℕ, μ {p} = n := by
    rw [show μ {p} = N.N w ({p} ∩ R) from Measure.restrict_apply (measurableSet_singleton _)]
    exact hnat {p} (measurableSet_singleton _)
  have hSimple (t : ℝ) : μ ({t} ×ˢ (univ : Set ℝ)) ≤ 1 := by
    rw [show μ ({t} ×ˢ (univ : Set ℝ)) = N.N w (({t} ×ˢ univ) ∩ R) from
      Measure.restrict_apply ((measurableSet_singleton _).prod MeasurableSet.univ)]
    by_cases ht : t ∈ Ioc (0:ℝ) (H:ℝ)
    · let r : NNReal := ⟨t,ht.1.le⟩
      have hle : r ≤ (H:NNReal) := by exact_mod_cast ht.2
      exact (measure_mono (by intro p hp; exact ⟨hp.1.1,hp.2.2⟩ :
        ({t} ×ˢ (univ : Set ℝ)) ∩ R ⊆ {t} ×ˢ B)).trans
        (htime r ht.1 hle)
    · have hempty : ({t} ×ˢ (univ : Set ℝ)) ∩ R = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact ht (by simpa [show p.1 = t from hp.1.1] using hp.2.1)
      rw [hempty,measure_empty]
      exact zero_le_one
  obtain ⟨F,hmem,hEq,hinj⟩ :=
    Kyprianou.Ch04.exercise45FiniteSimpleAtomMeasureV1 μ S hS hNat hSimple
  refine ⟨F,hEq,fun p => (hmem p).trans ?_,hinj⟩
  rw [show μ {p} = N.N w ({p} ∩ R) from Measure.restrict_apply (measurableSet_singleton _)]
  by_cases hp : p ∈ R
  · simp [Set.singleton_inter_of_mem hp,hp,R]
  · simp [Set.singleton_inter_of_notMem hp,hp,R]
