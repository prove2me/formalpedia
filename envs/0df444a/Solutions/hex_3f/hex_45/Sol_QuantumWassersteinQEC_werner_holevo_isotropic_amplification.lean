-- Prove2me | solution 1 for QuantumWassersteinQEC.werner_holevo_isotropic_amplification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:52:52.282494+00:00
-- url     : https://prove2.me/submissions/0c56a89c-9ce7-44f7-b758-ae3cddeec48a

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution (d : Int) (hd : 2 ≤ d) :
    0 < d * d - 1 ∧
    d * (d + 1) * (d - 1) + d * (d - 1) * (d + 1) = 2 * d * (d * d - 1) := by
  constructor
  · have hmul : 4 ≤ d * d := by
      have h1 : 2 * 2 ≤ d * 2 := Int.mul_le_mul_of_nonneg_right hd (by decide)
      have h2 : d * 2 ≤ d * d := Int.mul_le_mul_of_nonneg_left hd (by omega)
      omega
    omega
  · grind
