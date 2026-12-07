-- Prove2me | solution 1 for Kyprianou.Ch10.Round13.progeny_exit_lower_keeps_double_infinite
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T23:30:14.619272+00:00
-- url     : https://prove2.me/submissions/3f565d44-4f4a-46f4-8cc1-3fcdbadc28cc

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction upcross)
-- CARD-PREAMBLE-END

/-- When both physical exit times are infinite the repaired lower exit of
Theorem 10.7 still holds: the operational lower exit in the progeny clock is
retained. This is the content of the repair that the published counterexample
forced, checked on the double-infinite case. -/
theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω)
      (a : Kyprianou.Ch10.Time) (ω : Ω),
      Kyprianou.Ch10.StageD.extinction Y ω = (⊤ : Kyprianou.Ch10.Mass) →
      Kyprianou.Ch10.StageD.upcross Y a ω = (⊤ : Kyprianou.Ch10.Mass) →
      Kyprianou.Ch10.Bridges.stoppedProgenyV3 Y ω (Kyprianou.Ch10.StageD.extinction Y ω) < ⊤ →
      ω ∈ Kyprianou.Ch10.Bridges.LowerProgenyExitV3 Y a := by
  intro Ω _ Y a ω h1 h2 h3
  have hle : Kyprianou.Ch10.StageD.extinction Y ω ≤ Kyprianou.Ch10.StageD.upcross Y a ω := by
    calc (Kyprianou.Ch10.StageD.extinction Y ω) = (⊤ : Kyprianou.Ch10.Mass) := h1
      _ ≤ (⊤ : Kyprianou.Ch10.Mass) := le_top
      _ = (Kyprianou.Ch10.StageD.upcross Y a ω) := h2.symm
  exact ⟨hle, h3⟩
