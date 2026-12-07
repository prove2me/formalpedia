-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.critical_population_density_right_limit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T09:20:37.056491+00:00
-- url     : https://prove2.me/submissions/30bb1b2f-3fc9-46c0-bf13-38ca342263ae

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)
set_option autoImplicit false


theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x t : Time) (w : Ω)
    (hRc : Tendsto (fun s : Time => Y.process s w)
      (nhdsWithin t (Ici t)) (nhds (Y.process t w)))
    (hFin : Y.process t w ≠ ⊤)
    (a : ℕ → Time) (ha : Tendsto a atTop (nhds t)) (hge : ∀ n, t ≤ a n) :
    Tendsto (fun n => populationDensity Y 0 x (a n) w) atTop (nhds (populationDensity Y 0 x t w)) := by
  have h1 : Tendsto a atTop (nhdsWithin t (Ici t)) :=
    tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall hge⟩
  have h2 := hRc.comp h1
  have h3 := (ENNReal.tendsto_toReal hFin).comp h2
  unfold populationDensity
  simp only [zero_mul, Real.exp_zero, one_mul]
  exact ENNReal.tendsto_ofReal (h3.div_const _)
