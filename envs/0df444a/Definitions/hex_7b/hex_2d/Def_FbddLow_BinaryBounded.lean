-- Prove2me | Definitions.hex_7b.hex_2d.Def_FbddLow_BinaryBounded
-- name    : FbddLow_BinaryBounded
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T03:14:33.806484+00:00
-- url     : https://prove2.me/theorems/7b2d8131-56cb-54d2-8230-0353fb345674
-- title:
--   Bounded-degree bit-stream search
-- statement:
--   `boundedDegreeBitTrace` scans the positive moduli 1 through `cap` and returns whether any prepared bit-stream query succeeds for the given degree; its returned count includes the explicit range construction and query trace charges. Graph nodes and the zero mask are assumed already decoded. `rangeTrace` constructs the list 0 through n−1 and charges for each append. These counts describe the explicitly defined trace model, not standard bit-machine running time.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_2c.hex_c9.Def_FbddLow_BinaryPrepare

@[expose] public section

namespace FbddLow.BinaryStorage

/-- Explicitly construct `0, …, n-1`; charging the traversal needed by each
append avoids treating a library range construction as a free primitive. -/
def rangeTrace : ℕ → List ℕ × ℕ
  | 0 => ([], 1)
  | n + 1 =>
      let previous := rangeTrace n
      (previous.1 ++ [n], previous.2 + previous.1.length + 1)







/-- Scan positive moduli from one to cap. Inputs for each individual query
are prepared by its own counted bit-stream routines; graph nodes and the zero
mask are still assumed to be already decoded. -/
def boundedDegreeBitTrace (nodesL nodesR : List BitNode) (zero : List Bool)
    (d cap rootL rootR degree tL tR : ℕ) : Bool × ℕ :=
  let qs := rangeTrace cap
  let answer := anyBitTrace (fun q =>
    let r := preparedQueryBitTrace nodesL nodesR zero d (q + 1) rootL rootR degree tL tR
    (r.1, r.2 + q + 2)) qs.1
  (answer.1, qs.2 + answer.2 + 1)

















end FbddLow.BinaryStorage


