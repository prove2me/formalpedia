-- Prove2me | solution 1 for QuantumWassersteinQEC.ghz_corner_surplus_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:51:05.632238+00:00
-- url     : https://prove2.me/submissions/00bff9c2-91a8-43f4-a0e8-3dbc35019ad6

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution (d N : Int) (hd : 2 ≤ d) (hN : d ≤ N) :
    0 < d - 1 ∧
    0 ≤ N - d ∧
    (N - 1) + (d - 1) = N + (d - 2) ∧
    (N + (d - 2)) - (N - d) = 2 * (d - 1) := by
  omega
