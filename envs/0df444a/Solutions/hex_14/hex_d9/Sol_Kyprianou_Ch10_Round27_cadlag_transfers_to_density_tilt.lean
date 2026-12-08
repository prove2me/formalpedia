-- Prove2me | solution 1 for Kyprianou.Ch10.Round27.cadlag_transfers_to_density_tilt
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T18:36:11.261861+00:00
-- url     : https://prove2.me/submissions/301cddc3-20b5-46c9-94aa-93d3450dba45

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
-- CARD-PREAMBLE-END

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (x : Time) (f : Ω → Mass),
        HasCadlagPaths Y →
        ∀ᵐ ω ∂ (Y.law x).withDensity f,
          ∀ t : Time, ContinuousWithinAt (fun s => Y.process s ω) (Ici t) t := by
  intro Ω m Y x f hCad
  have hbase : ∀ᵐ ω ∂ Y.law x,
      ∀ t : Time, Tendsto (fun s : Time => Y.process s ω)
        (nhdsWithin t (Set.Ici t)) (nhds (Y.process t ω)) := by
    filter_upwards [hCad x] with ω hω
    intro t
    exact hω.1 t
  have hset (t : Time) : Ici t = Set.Ici t := by
    ext s
    simp [Ici, Set.Ici, le_iff_lt_or_eq]
  have heq : (fun ω : Ω => ∀ t : Time, Tendsto (fun s : Time => Y.process s ω)
        (nhdsWithin t (Set.Ici t)) (nhds (Y.process t ω)))
      =ᵐ[Y.law x] (fun _ => True) := by
    filter_upwards [hbase] with ω hω
    simp [hω]
  have htil :
      (fun ω : Ω => ∀ t : Time, Tendsto (fun s : Time => Y.process s ω)
        (nhdsWithin t (Set.Ici t)) (nhds (Y.process t ω)))
      =ᵐ[(Y.law x).withDensity f] (fun _ => True) :=
    (withDensity_absolutelyContinuous (Y.law x) f).ae_eq heq
  filter_upwards [htil] with ω hω
  intro t
  have hω' : ∀ t : Time, Tendsto (fun s : Time => Y.process s ω)
      (nhdsWithin t (Set.Ici t)) (nhds (Y.process t ω)) := hω.symm ▸ trivial
  show ContinuousWithinAt (fun s : Time => Y.process s ω) (Ici t) t
  rw [ContinuousWithinAt, hset t]
  exact hω' t
