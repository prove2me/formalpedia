-- Prove2me | solution 1 for AirrF40EseCriticalDimension.even_critical_dimension_phase_transition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:48:17.246074+00:00
-- url     : https://prove2.me/submissions/7a4063f0-9101-4e6b-8794-53787c31bcc3

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem solution (m : Nat) (hm : m ≥ 2) :
    (2 * (m - 1) > m + 1 ↔ m ≥ 4) ∧ (2 * (m - 1) = m + 1 ↔ m = 3) :=
  ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
