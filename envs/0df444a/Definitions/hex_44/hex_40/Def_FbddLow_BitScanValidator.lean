-- Prove2me | Definitions.hex_44.hex_40.Def_FbddLow_BitScanValidator
-- name    : FbddLow_BitScanValidator
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T04:57:07.918814+00:00
-- url     : https://prove2.me/theorems/4440ff62-7f27-5372-b9f7-572d80b1db74
-- title:
--   Sequential raw-bitmap validation of DAG live-set conditions
-- statement:
--   For live arrays of the expected size whose bitmaps all have width n, this scan checks each node using sequential lookups: output nodes have an empty live set; test nodes have earlier low/high children, contain the tested variable, and have child sets included in the current set with that variable removed. The scan itself does not validate bitmap widths; the enclosing decoder checks those separately. Its trace accounts for sequential accesses, bitmap copying/scans, and the listed finite-index/list charges, but is compositional and not a machine simulation.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_40.hex_a2.Def_FbddLow_BitValidator
import Definitions.hex_79.hex_4b.Def_FbddLow_BitLookup

@[expose] public section

namespace FbddLow

/-- Node validation using sequential lookups rather than unit-cost array
access. Charges include bitmap copies, node representation, and bounded index
comparisons. This remains a compositional trace, not a machine simulation. -/
def decodedArraysValidAtScanTrace {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord) (j : Fin s) : Bool × ℕ :=
  letI : Inhabited (SparseBDD.Op n s) := ⟨.out false⟩
  let current := rawArrayLookupTrace live j.val
  let operation := rawArrayLookupTrace ops j.val
  let base := current.2 + current.1.size + operation.2 + n + 2 * s + 1
  match operation.1 with
  | .out _ =>
      let check := rawSubsetWithCopyTrace current.1 (Array.replicate n false)
      (check.1, base + n + check.2 + 4)
  | .test i l r =>
      let left := rawArrayLookupTrace live l.val
      let right := rawArrayLookupTrace live r.val
      let bit := rawArrayLookupTrace current.1 i.val
      let mask := encodeFinBits i
      let lc := rawSubsetEraseTrace left.1 current.1 mask
      let rc := rawSubsetEraseTrace right.1 current.1 mask
      (decide (l < j) && decide (r < j) && bit.1 && lc.1 && rc.1,
        base + left.2 + left.1.size + right.2 + right.1.size + bit.2 +
          n + lc.2 + rc.2 + 2 * (s + 1) + 10)





def decodedArraysValidScanListTrace {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord) :
    List (Fin s) → Bool × ℕ
  | [] => (true, 1)
  | j :: js =>
      let here := decodedArraysValidAtScanTrace ops live j
      let tail := decodedArraysValidScanListTrace ops live js
      (here.1 && tail.1, 1 + here.2 + tail.2)





/-- Validate all nodes with explicit sequential accesses. The trace charges
construction of the finite index list but does not formalize its bit-level
implementation or finite-index comparisons. -/
def decodedArraysValidScanTrace {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array BitWord) : Bool × ℕ :=
  let checked := decodedArraysValidScanListTrace ops live (List.finRange s)
  (checked.1, checked.2 + s + 1)










end FbddLow


