-- Prove2me | solution 1 for F140GrassmannPolarSNF.wq_distance_perron
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:38:09.631787+00:00
-- url     : https://prove2.me/submissions/9e93f173-b1a7-48d4-a4ec-05f3fa3f0252

import Mathlib.Tactic

theorem solution (q : Int) :
    2 * ((q + 1) * (q * q + 1)) - 2 - q * (q + 1) = 2 * (q * (q * q)) + q * q + q := by
  ring
