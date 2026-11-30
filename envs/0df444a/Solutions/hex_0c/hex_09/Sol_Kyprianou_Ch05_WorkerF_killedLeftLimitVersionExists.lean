-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.killedLeftLimitVersionExists
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:07:20.99529+00:00
-- url     : https://prove2.me/submissions/9793517a-e5dc-4465-94f9-1f454a2acf7a

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

/-- Almost surely monotone subordinator paths have left limits; select the canonical order-theoretic left limit at every positive time. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal) (eta : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta) :
    ∃ Yleft : NNReal → Ω → ℝ, IsLeftLimitVersion P Y Yleft := by
  refine ⟨fun t w => Function.leftLim (fun s => Y s w) t, ?_⟩
  filter_upwards [hKilled.1.2] with w hw
  intro t ht
  exact hw.tendsto_leftLim t
