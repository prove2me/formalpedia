-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.reconstructed_population_horizon_laws
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:47:07.484311+00:00
-- url     : https://prove2.me/submissions/d27be1fc-21e6-4fdf-9391-e34df1e3c723

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x : Time)
    (hCd : HasCadlagPaths Y) (ν : Measure (Time → Mass)) (Q : Time → Measure Ω)
    (hAbs : ∀ t, Q t ≪ Y.law x)
    (hcons : ∀ s t : Time, s ≤ t → ∀ A : Set Ω, MeasurableSet[naturalPast Y s] A → Q t A = Q s A)
    (hLaw : ∀ t : Time, ν.map (fun p => fun s : Iic t => p s) =
        (Q t).map (fun w => fun s : Iic t => Y.process s.1 w)) :
    let d := fun (t : Time) (n : ℕ) => (Nat.ceil ((t : ℝ)*(2 : ℝ)^n) : Time) / (2 : Time)^n
    let R := fun (p : Time → Mass) (t : Time) =>
      limsup (fun n : ℕ => p (min (d t n) (t+1))) atTop
    (∀ t : Time, Measurable (fun p => R p t)) ∧
      ∀ t : Time, ν.map (fun p => fun s : Iic t => R p s) =
        (Q t).map (fun w => fun s : Iic t => Y.process s.1 w) := by
  let d := fun (t : Time) (n : ℕ) => (Nat.ceil ((t : ℝ)*(2 : ℝ)^n) : Time) / (2 : Time)^n
  let R := fun (p : Time → Mass) (t : Time) =>
    limsup (fun n : ℕ => p (min (d t n) (t+1))) atTop
  change (∀ t : Time, Measurable (fun p => R p t)) ∧ _
  refine ⟨fun t => Measurable.limsup (fun _ => measurable_pi_apply _),?_⟩
  intro t
  let S := fun (w : Ω) (s : Iic t) => Y.process s.1 w
  let T := fun (w : Ω) (s : Iic (t+1)) => Y.process s.1 w
  let pfx := fun (p : Time → Mass) (s : Iic (t+1)) => p s
  let U := fun (p : Iic (t+1) → Mass) (s : Iic t) =>
    limsup (fun n : ℕ =>
      p ⟨min (d s.1 n) (s.1+1),by
        change min (d s.1 n) (s.1+1) ≤ t+1
        exact (min_le_right _ _).trans (add_le_add s.2 le_rfl)⟩) atTop
  have hU : Measurable U :=
    measurable_pi_lambda _ fun s => Measurable.limsup (fun _ => measurable_pi_apply _)
  have hmS : Measurable S := measurable_pi_lambda _ fun j => Y.measurable_coordinate j.1
  have hmT : Measurable T := measurable_pi_lambda _ fun j => Y.measurable_coordinate j.1
  have hmR : Measurable pfx := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hST : U ∘ T =ᵐ[Q (t+1)] S := by
    filter_upwards [(hAbs (t+1)).ae_le (hCd x)] with w hw
    funext s
    let q := fun n => min (d s.1 n) (s.1+1)
    have hq : Tendsto q atTop (nhdsWithin s.1 (Ici s.1)) := by
      apply tendsto_nhdsWithin_iff.mpr
      have hd := AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto s.1
      refine ⟨?_,Eventually.of_forall fun n => le_min
        (AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal s.1 n) (le_add_of_nonneg_right zero_le_one)⟩
      have H := hd.min (tendsto_const_nhds (x := s.1+1))
      rw [min_eq_left (le_add_of_nonneg_right zero_le_one)] at H
      exact H
    exact ((hw.1 s.1).comp hq).limsup_eq
  have hQ : (Q (t+1)).map S = (Q t).map S := by
    ext A hA
    rw [Measure.map_apply hmS hA,Measure.map_apply hmS hA]
    exact hcons t (t+1) (le_add_of_nonneg_right zero_le_one) _
      ((Measurable.of_comap_le (show MeasurableSpace.comap S _ ≤ naturalPast Y t from le_rfl)) hA)
  change ν.map (fun p => fun s : Iic t => R p s) = (Q t).map S
  calc
    _ = (ν.map pfx).map U := (Measure.map_map hU hmR).symm
    _ = ((Q (t+1)).map T).map U := congrArg (Measure.map U) (hLaw (t+1))
    _ = (Q (t+1)).map (U ∘ T) := Measure.map_map hU hmT
    _ = (Q (t+1)).map S := Measure.map_congr hST
    _ = _ := hQ
