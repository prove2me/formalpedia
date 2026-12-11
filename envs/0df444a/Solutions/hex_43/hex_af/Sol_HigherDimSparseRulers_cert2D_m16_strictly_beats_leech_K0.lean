-- Prove2me | solution 1 for HigherDimSparseRulers.cert2D_m16_strictly_beats_leech_K0
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:42:58.947566+00:00
-- url     : https://prove2.me/submissions/be4e67dc-7f49-4887-86eb-4bd1b1d3a42e

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution :
    massNum16 * massNum16 * D16 * (100000 : Nat) ^ 2 <
    massDen16 * massDen16 * floorNum16 * (243446 : Nat) ^ 2 := by
  decide
