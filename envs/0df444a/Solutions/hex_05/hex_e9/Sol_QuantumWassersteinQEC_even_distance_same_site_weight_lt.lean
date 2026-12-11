-- Prove2me | solution 1 for QuantumWassersteinQEC.even_distance_same_site_weight_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:48:44.039173+00:00
-- url     : https://prove2.me/submissions/4dbf18c1-b178-4ec6-827b-4ad6d9dd9eef

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution (t wE wF : Nat)
    (ht : 1 ≤ t) (hE : wE ≤ t - 1) (hF : wF ≤ t - 1) :
    wE + 1 + wF < 2 * t := by
  omega
