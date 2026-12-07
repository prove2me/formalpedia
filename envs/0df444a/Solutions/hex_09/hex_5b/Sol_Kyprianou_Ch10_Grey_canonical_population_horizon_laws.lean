-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.canonical_population_horizon_laws
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:49:21.218811+00:00
-- url     : https://prove2.me/submissions/84d8aa98-d8a0-4940-8c6a-baf49a64591a

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_46.hex_65.Thm_Kyprianou_Ch10_Grey_canonical_population_finite_marginals
import Mathlib.MeasureTheory.Constructions.Projective

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (Q : Time → Measure Ω) (hprob : ∀ t, IsProbabilityMeasure (Q t))
    (hcons : ∀ s t : Time, s ≤ t → ∀ A : Set Ω, MeasurableSet[naturalPast Y s] A → Q t A = Q s A) :
    ∃ ν : Measure (Time → Mass), IsProbabilityMeasure ν ∧
      ∀ t : Time, ν.map (fun p => fun s : Iic t => p s) =
        (Q t).map (fun w => fun s : Iic t => Y.process s.1 w) := by
  classical
  obtain ⟨ν,hν,h⟩ := Kyprianou.Ch10.Grey.canonical_population_finite_marginals Y Q hprob hcons
  refine ⟨ν,hν,?_⟩
  intro t
  let R := fun (p : Time → Mass) (s : Iic t) => p s
  let S := fun (w : Ω) (s : Iic t) => Y.process s.1 w
  have hR : Measurable R := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hS : Measurable S := measurable_pi_lambda _ fun s => Y.measurable_coordinate s.1
  let P (I : Finset (Iic t)) := ((Q t).map S).map I.restrict
  letI := hprob t
  haveI hFinite (I : Finset (Iic t)) : IsFiniteMeasure (P I) :=
    Measure.isFiniteMeasure_map _ _
  have hP₁ : IsProjectiveLimit (ν.map R) P := by
    intro I
    let e : Iic t ↪ Time := ⟨Subtype.val,Subtype.val_injective⟩
    let J := I.map e
    have hJ (j : Time) (hj : j ∈ J) : j ≤ t := by
      obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hj
      exact s.2
    let W : (J → Mass) → (I → Mass) := fun a i =>
      a ⟨i.1.1,Finset.mem_map.mpr ⟨i.1,i.2,rfl⟩⟩
    have hW : Measurable W := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have hνJ := h t J hJ
    change (ν.map R).map I.restrict = ((Q t).map S).map I.restrict
    rw [Measure.map_map (Finset.measurable_restrict I) hR,
      Measure.map_map (Finset.measurable_restrict I) hS]
    have hWν := Measure.map_map (μ := ν) hW (Finset.measurable_restrict J)
    have hWQ := Measure.map_map (μ := Q t) hW
      (measurable_pi_lambda _ fun j : J => Y.measurable_coordinate j.1)
    exact hWν.symm.trans ((congrArg (Measure.map W) hνJ).trans hWQ)
  have hP₂ : IsProjectiveLimit ((Q t).map S) P := fun _ => rfl
  exact hP₁.unique hP₂
