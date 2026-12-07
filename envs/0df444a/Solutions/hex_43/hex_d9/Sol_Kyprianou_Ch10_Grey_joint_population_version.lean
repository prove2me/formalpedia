-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.joint_population_version
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:47:16.482058+00:00
-- url     : https://prove2.me/submissions/958ad573-cb98-4973-b0c1-c2cc024a30b1

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
set_option maxHeartbeats 550000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y) :
    ∃ H : Time × Ω → Mass, Measurable H ∧
      ∀ x : Time, ∀ᵐ w ∂Y.law x, ∀ s : Time, H (s,w) = Y.process s w := by
  let J := fun (n : ℕ) (t : Time) => Nat.ceil ((t : ℝ) * (2 : ℝ)^n)
  let d := fun (n k : ℕ) => (k : Time) / (2 : Time)^n
  let Q := fun (n : ℕ) (p : Time × Ω) => Y.process (d n (J n p.1)) p.2
  have hQ (n : ℕ) : Measurable (Q n) := by
    have hm : Measurable (fun p : Time × Ω => J n p.1) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).mul_const _)
    have hs : Measurable (fun p : ℕ × Ω => Y.process (d n p.1) p.2) :=
      measurable_from_prod_countable_right (fun k => Y.measurable_coordinate (d n k))
    exact hs.comp (hm.prodMk measurable_snd)
  let H := fun p : Time × Ω => limsup (fun n : ℕ => Q n p) atTop
  have hH : Measurable H := Measurable.limsup hQ
  refine ⟨H, hH, ?_⟩
  intro x
  filter_upwards [hY x] with w hw
  intro s
  have ht : Tendsto (fun n : ℕ => d n (J n s)) atTop (nhdsWithin s (Ici s)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto s,
      Eventually.of_forall (AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal s)⟩
  have hlim := Tendsto.limsup_eq ((hw.1 s).comp ht)
  change limsup (fun n : ℕ => Y.process (d n (J n s)) w) atTop = Y.process s w
  exact hlim
