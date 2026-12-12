-- Prove2me | solution 1 for QuantumMetrologyGeometry.fujiwara_imai_dephasing_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:29:45.260799+00:00
-- url     : https://prove2.me/submissions/ba7ee6a3-1c05-476a-b040-49e90c4577c2

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (N q u : Int) :
    let den := 1 + (N - 1) * q * q
    let obj := N * (1 + u * u + 2 * q * u) + N * (N - 1) * (1 + q * u) * (1 + q * u)
    den * obj - N * N * (1 - q * q) =
      N * (den * u + N * q) * (den * u + N * q) := by
  dsimp only
  grind
