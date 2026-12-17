-- Prove2me | solution 1 for GlobalTheory.FlagFibre.measurePreserving_curry
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T06:05:43.137428+00:00
-- url     : https://prove2.me/submissions/0190d214-5215-407a-8a14-c981cb7b70bf

import Mathlib

open Matrix NumberField MeasureTheory
open scoped ComplexOrder ENNReal
noncomputable section

theorem solution (ι κ : Type) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℂ) volume volume := by
  classical
  have h : MeasurePreserving (MeasurableEquiv.curry ι κ ℂ).symm volume volume := by
    refine ⟨(MeasurableEquiv.curry ι κ ℂ).symm.measurable, ?_⟩
    show Measure.map _ volume = Measure.pi fun _ => volume
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply (MeasurableEquiv.curry ι κ ℂ).symm.measurable (MeasurableSet.univ_pi hs)]
    have : (MeasurableEquiv.curry ι κ ℂ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
      ext g
      simp [MeasurableEquiv.curry, Prod.forall]
    rw [this, volume_pi_pi]
    simp_rw [volume_pi_pi]
    rw [Fintype.prod_prod_type]
  simpa using h.symm
