-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_traces
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:37:57.313694+00:00
-- url     : https://prove2.me/submissions/ca15f2c6-b043-456f-b7b1-1986d51617f2

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution :
    mat4Tr pauliL0 = GInt.zero ∧
    mat4Tr (mat4Mul pauliL0 pauliL0) = ⟨12, 0⟩ ∧
    mat4Tr (mat4Mul (mat4Mul pauliL0 pauliL0) pauliL0) = ⟨-24, 0⟩ := by
  decide
