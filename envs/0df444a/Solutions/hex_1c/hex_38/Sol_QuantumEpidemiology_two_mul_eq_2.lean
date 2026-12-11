-- Prove2me | solution 2 for QuantumEpidemiology.two_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:21:56.9645+00:00
-- url     : https://prove2.me/submissions/0c01c648-db65-4945-b882-3d5696302873

import Mathlib.Tactic

theorem solution (x : Int) : 2 * x = x + x := by ring
