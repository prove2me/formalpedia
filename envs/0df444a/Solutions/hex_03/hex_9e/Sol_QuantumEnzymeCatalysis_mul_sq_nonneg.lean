-- Prove2me | solution 1 for QuantumEnzymeCatalysis.mul_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:59:23.978162+00:00
-- url     : https://prove2.me/submissions/36de9971-2839-42ad-b5d3-86da8c601201

import Theorems.hex_fe.hex_97.Thm_QuantumEnzymeCatalysis_sq_nonneg

open QuantumEnzymeCatalysis

theorem solution (a x : Int) (ha : 0 ≤ a) : 0 ≤ a * (x * x) :=
  Int.mul_nonneg ha (sq_nonneg x)
