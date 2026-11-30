-- Prove2me | solution 1 for Kyprianou.Ch03.levy_shifted_process_tendsto_zero_ae
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:03:37.299133+00:00
-- url     : https://prove2.me/submissions/665e2bd6-f506-4604-abcb-c6010a6ad3a1

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal Topology

set_option autoImplicit false

/-!
Wormhole: càdlàg right-continuity ⇒ shifted increments → 0 (math.PR ← math.GN).
-/

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (t : NNReal) :
    ∀ᵐ ω ∂P, Tendsto (fun u : NNReal => X (t + u) ω - X t ω) (nhds 0) (nhds 0) := by
  filter_upwards [hX.cadlag_ae] with ω hω
  have hrc : ContinuousWithinAt (fun s => X s ω) (Ici t) t :=
    (hω t).1  -- IsCadlagAt.left = ContinuousWithinAt
  have hadd : Tendsto (fun u : NNReal => t + u) (nhds 0) (nhds t) := by
    simpa using (continuous_const_add (t : NNReal)).continuousAt.tendsto (x := (0 : NNReal))
  have hwithin : ∀ᶠ u in nhds (0 : NNReal), t + u ∈ Ici t := by
    filter_upwards with u
    exact le_add_of_nonneg_right (bot_le : (0 : NNReal) ≤ u)
  have hmap : Tendsto (fun u : NNReal => t + u) (nhds 0) (nhdsWithin t (Ici t)) :=
    tendsto_nhdsWithin_iff.2 ⟨hadd, hwithin⟩
  have hXt : Tendsto (fun u : NNReal => X (t + u) ω) (nhds 0) (nhds (X t ω)) :=
    hrc.tendsto.comp hmap
  have hsub :
      Tendsto (fun u : NNReal => X (t + u) ω - X t ω) (nhds 0) (nhds (X t ω - X t ω)) :=
    hXt.sub tendsto_const_nhds
  simpa using hsub
