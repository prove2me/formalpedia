-- Prove2me | Definitions.hex_bc.hex_3b.Def_FbddLow_BinaryMask
-- name    : FbddLow_BinaryMask
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T03:32:44.333901+00:00
-- url     : https://prove2.me/theorems/bc3be471-fe58-5502-bc43-6ccb7c76d95b
-- title:
--   Greedy trial restriction and bounded-query cost expression
-- statement:
--   `greedyStepBitTrace` constructs the one-hot index of a variable, writes `true` at that position in a trial mask, and retains the trial mask exactly when the bounded-degree query succeeds; otherwise it keeps the original mask. `boundedDegreeBitCostBound` defines an arithmetic upper-bound expression using the sparsity cap and prepared-query cost expression. The step count is an explicit trace-model count, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_7b.hex_2d.Def_FbddLow_BinaryBounded

@[expose] public section

namespace FbddLow.BinaryStorage









/-- Try to force one variable to zero and retain that restriction exactly
when the bounded degree oracle still finds a candidate. -/
def greedyStepBitTrace (nodesL nodesR : List BitNode) (mask : List Bool)
    (d cap rootL rootR degree tL tR i : ℕ) : List Bool × ℕ :=
  let index := oneHotIndexTrace i
  let trial := writeTrace mask index.1 true
  let query := boundedDegreeBitTrace nodesL nodesR trial.1 d cap rootL rootR degree tL tR
  (if query.1 then trial.1 else mask, index.2 + trial.2 + query.2 + 1)



def boundedDegreeBitCostBound (n s m d S : ℕ) : ℕ :=
  let cap := SparseBDD.cap n S
  (cap + 1) ^ 2 + cap * (preparedQueryBitCostBound n s m d cap + cap + 3) + 2









end FbddLow.BinaryStorage


