-- Prove2me | solution 1 for RefractedLevy2010.Bridges.weakClosedEventBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:43:59.812806+00:00
-- url     : https://prove2.me/submissions/9a7204f9-3e2e-4bdc-b32f-3bb7b6b9fb19

import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section

theorem solution {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → E) (Y : Ω' → E)
    (hLaw : TendstoInDistribution X atTop Y (fun _ => P) Q)
    (A : Set E) (hA : IsClosed A) (p : ℝ≥0∞)
    (hLim : Q (Y ⁻¹' A) < p) :
    ∀ᶠ n in atTop, P (X n ⁻¹' A) ≤ p := by
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hLaw.tendsto hA
  change limsup (fun n => P.map (X n) A) atTop ≤ Q.map Y A at h
  have hEq (n : ℕ) : P.map (X n) A = P (X n ⁻¹' A) :=
    Measure.map_apply_of_aemeasurable (hLaw.forall_aemeasurable n) hA.measurableSet
  simp_rw [hEq,Measure.map_apply_of_aemeasurable hLaw.aemeasurable_limit hA.measurableSet] at h
  exact (eventually_lt_of_limsup_lt (h.trans_lt hLim) ⟨⊤,Eventually.of_forall (fun _ => le_top)⟩).mono
    (fun _ hh => hh.le)
