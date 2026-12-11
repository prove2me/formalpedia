-- Prove2me | solution 1 for QuantumChannelDiscrimination.pauli_qubit_ceiling_tightness_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:10:30.713783+00:00
-- url     : https://prove2.me/submissions/d1d78a0f-37f0-46cf-abf1-f2bbe3983d2d

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (M : Int) (hM : 0 ≤ M) :
    iabs (M + M + M) + iabs (M - M - M) +
      iabs (-M + M - M) + iabs (-M - M + M) = 6 * M := by
  unfold iabs
  split <;> split <;> split <;> split <;> omega
