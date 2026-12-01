-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.restrictedIntegralLowerBoundFromPointwise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:20:05.536176+00:00
-- url     : https://prove2.me/submissions/7b28ce36-a6e3-4cbe-8fd1-45482ebb6cd1

import Mathlib
open MeasureTheory
set_option autoImplicit false
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] (f : Omega → Real) (c : Real) (E : Set Omega) (hf : Integrable f P) (hfc : ∀ w, c ≤ f w) : c * P.real E ≤ ∫ w in E, f w ∂P := by
  have hRHS : Integrable (fun _ : Omega => c) (P.restrict E) := integrable_const c
  have hmeas : (P.restrict E).real Set.univ = P.real E := by rw [measureReal_restrict_apply_univ]
  have hmem : ∀ᵐ w ∂P.restrict E, c ≤ f w := by
    filter_upwards with w; exact hfc w
  have hm : ∫ w in E, c ∂P ≤ ∫ w in E, f w ∂P := by
    exact integral_mono_ae hRHS hf.restrict hmem
  rwa [integral_const, smul_eq_mul, mul_comm, hmeas] at hm
