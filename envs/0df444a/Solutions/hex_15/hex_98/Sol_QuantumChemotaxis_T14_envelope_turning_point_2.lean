-- Prove2me | solution 2 for QuantumChemotaxis.T14_envelope_turning_point
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:01:36.23124+00:00
-- url     : https://prove2.me/submissions/ff5cdf4f-5bda-4cfb-b7c5-7dd97a831e9c

theorem solution (rn rd : Int) :
    rd * rd + 2 * (2 * (rd * rd) + 4 * (rn * rn)) + 4 * (rd * rd - 5 * (rn * rn)) =
    3 * (3 * (rd * rd) - 4 * (rn * rn)) := by
  omega
