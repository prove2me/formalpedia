-- Prove2me | Definitions.hex_84.hex_ac.Def_FbddLow_BinaryLeast
-- name    : FbddLow_BinaryLeast
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T03:44:59.192123+00:00
-- url     : https://prove2.me/theorems/84aca380-621f-5b58-9c55-8c46e6ae758a
-- title:
--   Least successful degree search
-- statement:
--   `firstBitTrace` visits a list in order and returns the first element whose Boolean callback succeeds, or `none` if none succeeds, adding the callback's explicit trace count and list-visit charges. `leastDegreeBitTrace` applies this search to degrees 0 through d, with each callback running the bounded-degree bit-stream search. Counts refer only to the explicit trace model, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_9d.hex_73.Def_FbddLow_BinaryGreedy

@[expose] public section

namespace FbddLow.BinaryStorage

/-- Return the first successful element, charging every visited node and the
actual callback's traced operations. -/
def firstBitTrace {α : Type} (f : α → Bool × ℕ) : List α → Option α × ℕ
  | [] => (none, 1)
  | x :: xs =>
      let head := f x
      if head.1 then (some x, head.2 + 1)
      else let tail := firstBitTrace f xs; (tail.1, head.2 + tail.2 + 1)





/-- Search degree values from zero upward; each callback scans all relevant
moduli and builds its own counted bit tables. -/
def leastDegreeBitTrace (nodesL nodesR : List BitNode) (mask : List Bool)
    (d cap rootL rootR tL tR : ℕ) : Option ℕ × ℕ :=
  let degrees := rangeTrace (d + 1)
  let answer := firstBitTrace (fun k =>
    boundedDegreeBitTrace nodesL nodesR mask d cap rootL rootR k tL tR) degrees.1
  (answer.1, degrees.2 + answer.2 + 1)















end FbddLow.BinaryStorage


