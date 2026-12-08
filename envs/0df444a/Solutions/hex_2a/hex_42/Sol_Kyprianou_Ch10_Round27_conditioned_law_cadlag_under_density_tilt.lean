-- Prove2me | solution 1 for Kyprianou.Ch10.Round27.conditioned_law_cadlag_under_density_tilt
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T18:39:16.444074+00:00
-- url     : https://prove2.me/submissions/0b80112f-f6e1-466b-847a-d2f7efd5d5d8

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)
-- CARD-PREAMBLE-END

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (ρ : ℝ) (x t : Time) (C : Conditioning.CandidateLaw Ω),
        0 < t →
        (∀ (A : Set Ω), MeasurableSet A →
          C.tilted A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) →
        HasCadlagPaths Y →
        ∀ᵐ ω ∂ C.tilted,
          ∀ s : Time, ContinuousWithinAt (fun u => Y.process u ω) (Ici s) s
:= by
  intro Ω m Y ρ x t C ht hclause hCad
  have hEq : C.tilted = (Y.law x).withDensity (populationDensity Y ρ x t) := by
    refine Measure.ext ?_
    intro A hA
    have h := hclause A hA
    rw [withDensity_apply (populationDensity Y ρ x t) hA]
    exact h
  rw [hEq]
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
      =ᵐ[(Y.law x).withDensity (populationDensity Y ρ x t)] (fun _ => True) :=
    (withDensity_absolutelyContinuous (Y.law x) (populationDensity Y ρ x t)).ae_eq heq
  filter_upwards [htil] with ω hω
  intro s
  have hω' : ∀ t : Time, Tendsto (fun s : Time => Y.process s ω)
      (nhdsWithin t (Set.Ici t)) (nhds (Y.process t ω)) := hω.symm ▸ trivial
  show ContinuousWithinAt (fun u : Time => Y.process u ω) (Ici s) s
  rw [ContinuousWithinAt, hset s]
  exact hω' s
