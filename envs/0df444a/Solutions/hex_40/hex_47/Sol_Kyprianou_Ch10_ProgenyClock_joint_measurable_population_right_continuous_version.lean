-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.joint_measurable_population_right_continuous_version
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:20:07.709388+00:00
-- url     : https://prove2.me/submissions/20f9b6c7-0b4c-4f90-b98c-e19a5bcfb81d

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time) :
    ∃ H : ℝ × Ω → Mass, Measurable H ∧
      ∀ᵐ w ∂Y.law x, ∀ s : ℝ, H (s,w) = Y.process s.toNNReal w := by
  let J := fun (n : ℕ) (t : Time) => Nat.ceil ((t : ℝ) * (2 : ℝ)^n)
  let d := fun (n k : ℕ) => (k : Time) / (2 : Time)^n
  let Q := fun (n : ℕ) (p : ℝ × Ω) => Y.process (d n (J n p.1.toNNReal)) p.2
  have hQ (n : ℕ) : Measurable (Q n) := by
    have hm : Measurable (fun p : ℝ × Ω => J n p.1.toNNReal) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp
        (measurable_real_toNNReal.comp measurable_fst)).mul_const _)
    have hs : Measurable (fun p : ℕ × Ω => Y.process (d n p.1) p.2) :=
      measurable_from_prod_countable_right (fun k => Y.measurable_coordinate (d n k))
    exact hs.comp (hm.prodMk measurable_snd)
  let H := fun p : ℝ × Ω => limsup (fun n : ℕ => Q n p) atTop
  have hH : Measurable H := Measurable.limsup hQ
  refine ⟨H,hH,?_⟩
  filter_upwards [hY x] with w hw
  intro s
  let t := s.toNNReal
  have ht : Tendsto (fun n : ℕ => d n (J n t)) atTop (nhdsWithin t (Ici t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t,
      Eventually.of_forall (AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal t)⟩
  have hh := (hw.1 t).comp ht
  exact Tendsto.limsup_eq hh

