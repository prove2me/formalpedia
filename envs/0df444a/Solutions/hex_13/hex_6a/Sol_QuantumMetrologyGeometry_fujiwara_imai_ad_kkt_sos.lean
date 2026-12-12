-- Prove2me | solution 1 for QuantumMetrologyGeometry.fujiwara_imai_ad_kkt_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:30:56.54467+00:00
-- url     : https://prove2.me/submissions/f73bd710-4213-4290-b259-fcb9b16edb2b

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (N g b u : Int) (hN : 2 ≤ N) :
    let den := 4 * b + (N - 4) * g
    let quad :=
      (4 * b - 3 * g) * u * u - 4 * (b - g) * u * b + (b - g) * b * b +
      (N - 1) * g * u * u
    -- (1) Exact 1D SOS optimality along active line b1 = u
    den * quad - N * g * (b - g) * b * b =
      (den * u - 2 * (b - g) * b) * (den * u - 2 * (b - g) * b) ∧
    -- (2) Unique KKT multiplier tau = (N - 2) / (2*(N - 1)) in [0, 1/2)
    0 ≤ N - 2 ∧ N - 2 < 2 * (N - 1) ∧
    -- (3) Exact 2D KKT stationarity (d_u = 0, d_v = 0), active constraint b1 = u*, and strict gap a1 - a0
    -2 * (b - g) * (den - 2 * (b - g)) + 2 * (b - g) * (N * b - (N - 2) * (b - g)) = 0 ∧
    2 * g * (-(N - 2) * (b - g)) + (N - 2) * g * (2 * (b - g)) = 0 ∧
    (b - g) * (den - 2 * (b - g)) + g * (-(N - 2) * (b - g)) = b * (2 * (b - g)) ∧
    (b - g) * (den - 2 * (b - g)) * (den - 2 * (b - g)) +
      g * ((N - 2) * (b - g)) * ((N - 2) * (b - g)) -
      b * (2 * (b - g)) * (2 * (b - g)) = N * N * g * (b - g) * b := by
  dsimp only
  refine ⟨by grind, by omega, by omega, by grind, by grind, by grind, by grind⟩
