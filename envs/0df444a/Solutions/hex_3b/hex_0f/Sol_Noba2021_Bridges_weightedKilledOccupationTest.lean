-- Prove2me | solution 1 for Noba2021.Bridges.weightedKilledOccupationTest
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:40:19.043246+00:00
-- url     : https://prove2.me/submissions/d2174f47-9c41-41f9-ac0b-005c184b53b5

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω T V : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace V]
    (P : Measure Ω) [SFinite P] (m : Measure T) [SFinite m]
    (U : Measure V) (X : T × Ω → V) (hX : Measurable X)
    (S : Set (T × Ω)) (hS : MeasurableSet S) (d : T → ℝ≥0∞) (hd : Measurable d)
    (hU : ∀ A : Set V, MeasurableSet A →
      U A = ∫⁻ t, d t * P {ω | (t,ω)∈S ∧ X (t,ω)∈A} ∂m)
    (f : V → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y,f y ∂U) =
      ∫⁻ t, ∫⁻ ω, S.indicator (fun p => d p.1*f (X p)) (t,ω) ∂P ∂m := by
  let k : T × Ω → ℝ≥0∞ := S.indicator (fun p => d p.1)
  have hk : Measurable k := (hd.comp measurable_fst).indicator hS
  have he : U=((m.prod P).withDensity k).map X := by
    ext A hA
    rw [hU A hA,Measure.map_apply hX hA,withDensity_apply _ (hX hA),
      ← lintegral_indicator (hX hA)]
    have he (p : T × Ω) :
        (X ⁻¹' A).indicator k p = (S∩X ⁻¹' A).indicator (fun z => d z.1) p := by
      by_cases h : p∈S <;> by_cases h' : X p∈A <;>
        simp [k, h, h', Set.indicator, Set.mem_inter_iff]
    simp_rw [he]
    let G : T × Ω → ℝ≥0∞ := (S∩X ⁻¹' A).indicator (fun z => d z.1)
    have hG : Measurable G := (hd.comp measurable_fst).indicator (hS.inter (hX hA))
    change _ = ∫⁻ p,G p ∂m.prod P
    rw [lintegral_prod G hG.aemeasurable]
    apply lintegral_congr
    intro t
    let B : Set Ω := {ω | (t,ω)∈S ∧ X (t,ω)∈A}
    have hB : MeasurableSet B :=
      (hS.inter (hX hA)).preimage (measurable_const.prodMk measurable_id)
    have hEq (ω : Ω) : (S∩X ⁻¹' A).indicator (fun p : T × Ω => d p.1) (t,ω) =
        B.indicator (fun _ => d t) ω := by rfl
    change d t*P B=∫⁻ ω,(S∩X ⁻¹' A).indicator (fun p : T × Ω => d p.1) (t,ω) ∂P
    simp_rw [hEq]
    rw [lintegral_indicator hB,lintegral_const,Measure.restrict_apply_univ]
  rw [he,lintegral_map hf hX]
  rw [lintegral_withDensity_eq_lintegral_mul _ hk (show Measurable (fun p => f (X p)) from hf.comp hX)]
  have hEq (p : T × Ω) :
      k p * f (X p)=S.indicator (fun z => d z.1*f (X z)) p := by
    by_cases h : p∈S <;> simp [k,h]
  change (∫⁻ p,k p * f (X p) ∂m.prod P)=_
  simp_rw [hEq]
  exact lintegral_prod (S.indicator (fun p => d p.1*f (X p)))
    (((hd.comp measurable_fst).mul (hf.comp hX)).indicator hS).aemeasurable
