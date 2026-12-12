-- Prove2me | solution 1 for DegenerateFlexibleColoring.T08_conflict_graph_improvement
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:48:04.953388+00:00
-- url     : https://prove2.me/submissions/24b6955a-d162-47b6-9218-5eab03a4a8a9

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (d s c : Nat) (hc : c ≤ d + 1) :
    c * (1 + d * (d + s)) ≤ (d + 1) * (1 + d * (d + s)) :=
  Nat.mul_le_mul_right (1 + d * (d + s)) hc
