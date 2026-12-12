-- Prove2me | solution 2 for QuditBH.oddEdgeColor_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:00:36.025408+00:00
-- url     : https://prove2.me/submissions/d9b86dfd-1a25-41f3-9bf8-0988376cdd4b

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (K u v : Nat) (hK : 0 < K) : oddEdgeColor K u v < K :=
  Nat.mod_lt _ hK
