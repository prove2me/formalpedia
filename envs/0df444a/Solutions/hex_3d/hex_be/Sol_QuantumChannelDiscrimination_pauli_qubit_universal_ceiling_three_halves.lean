-- Prove2me | solution 1 for QuantumChannelDiscrimination.pauli_qubit_universal_ceiling_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:10:13.927954+00:00
-- url     : https://prove2.me/submissions/5eae25fb-e038-4b31-9705-fb5a556be7d9

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (lx ly lz M : Int)
    (hx1 : -M ≤ lx) (hx2 : lx ≤ M)
    (hy1 : -M ≤ ly) (hy2 : ly ≤ M)
    (hz1 : -M ≤ lz) (hz2 : lz ≤ M) :
    iabs (lx + ly + lz) + iabs (lx - ly - lz) +
      iabs (-lx + ly - lz) + iabs (-lx - ly + lz) ≤ 6 * M := by
  unfold iabs
  split <;> split <;> split <;> split <;> omega
