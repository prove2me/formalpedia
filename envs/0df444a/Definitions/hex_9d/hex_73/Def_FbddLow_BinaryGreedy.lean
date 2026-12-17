-- Prove2me | Definitions.hex_9d.hex_73.Def_FbddLow_BinaryGreedy
-- name    : FbddLow_BinaryGreedy
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T03:34:28.374324+00:00
-- url     : https://prove2.me/theorems/9d739ff9-b18f-576c-acfc-afe1fff90e47
-- title:
--   Greedy bit-mask restriction loop
-- statement:
--   `greedyRunBitTrace` processes the supplied variable-index list in order, applying `greedyStepBitTrace` at each index and threading the Boolean restriction mask through the loop. Graph-node streams are assumed prepared. Its returned count is the sum of explicit step and traversal charges, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_bc.hex_3b.Def_FbddLow_BinaryMask

@[expose] public section

namespace FbddLow.BinaryStorage

/-- Run the real greedy variable loop using and updating only its Boolean
restriction mask. The graph node streams are prepared inputs. -/
def greedyRunBitTrace (nodesL nodesR : List BitNode) (d cap rootL rootR degree tL tR : ℕ) :
    List ℕ → List Bool → List Bool × ℕ
  | [], mask => (mask, 1)
  | i :: rest, mask =>
      let step := greedyStepBitTrace nodesL nodesR mask d cap rootL rootR degree tL tR i
      let tail := greedyRunBitTrace nodesL nodesR d cap rootL rootR degree tL tR rest step.1
      (tail.1, step.2 + tail.2 + 1)








end FbddLow.BinaryStorage


