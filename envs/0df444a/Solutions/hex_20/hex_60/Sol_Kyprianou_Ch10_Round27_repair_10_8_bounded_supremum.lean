-- Prove2me | solution 1 for Kyprianou.Ch10.Round27.repair_10_8_bounded_supremum
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T18:22:44.853771+00:00
-- url     : https://prove2.me/submissions/36228d1d-6964-40e0-8a12-fdd33ff5960c

import Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2
import Theorems.hex_b9.hex_06.Thm_Kyprianou_Ch10_result_10_8_v2

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup MechanismGrows GreyAtInfinity)
-- CARD-PREAMBLE-END

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
      HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      (∀ x : Time, 0 < x →
        Y.law x {ω | populationSup Y ω < ⊤} =
          Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass))) ∧
      ((∀ x : Time, 0 < x → Y.law x {ω | populationSup Y ω < ⊤} = 1) ↔
        ¬ SupercriticalMechanism (Mechanism.psi T)) := by
  intro Ω m Y T hB hM hCd hAbs hID hk hg hG
  have h := Kyprianou.Ch10.result_10_8_v2 Ω m Y T hB hM hCd hAbs hID hk hg
  exact ⟨h.2.1, h.2.2⟩
