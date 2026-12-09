-- Prove2me | Definitions.hex_e3.hex_22.Def_DynApproxIdx_Main_DeferredFIFO
-- name    : DynApproxIdx_Main_DeferredFIFO
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:15:53.189826+00:00
-- url     : https://prove2.me/theorems/e322d04b-0613-51ee-9a21-f33a0035be50
-- title:
--   Incremental generation of snapshot and queued replay edits
-- statement:
--   A phase state stores a snapshot cursor and the released edits still waiting. The next service batch reads just the requested snapshot letters and then takes the remaining quota from the external FIFO. This preserves the order while making phase creation constant time when given a frozen text handle.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Appendix A, scheduled background updates.

import Definitions.hex_37.hex_e1.Def_DynApproxIdx_Main_SnapshotScript

namespace DynApproxIdx.Main

/-- The buffered part of the background workload contains only edits which arrived
after the snapshot was frozen. The cursor is an index into that frozen snapshot. -/
structure DeferredQueue where
  cursor : ℕ
  edits : List Op

def snapshotJobs (k : ℕ) (T : List ℕ) : ℕ :=
  let s := max T.length (2^k)
  s + (s-T.length)

/-- The next virtual edit needs at most one indexed letter from the frozen text.
The caller uses this only below snapshotJobs k T. -/
def snapshotJob (k : ℕ) (T : List ℕ) (i : ℕ) : Op :=
  if i < max T.length (2^k) then .ins i (T[i]?.getD 0) else .del T.length

def snapshotBatch (k : ℕ) (T : List ℕ) (i n : ℕ) : List Op :=
  (List.range n).map fun a => snapshotJob k T (i+a)

def DeferredQueue.fromSnapshot (z : DeferredQueue) (len service : ℕ) : ℕ :=
  min service (len-z.cursor)

def DeferredQueue.next (z : DeferredQueue) (len service : ℕ) (arrivals : List Op) : DeferredQueue :=
  let sn := z.fromSnapshot len service
  ⟨z.cursor+sn, (z.edits++arrivals).drop (service-sn)⟩

def DeferredQueue.issue (z : DeferredQueue) (k : ℕ) (T : List ℕ)
    (service : ℕ) (arrivals : List Op) : List Op :=
  let sn := z.fromSnapshot (snapshotJobs k T) service
  snapshotBatch k T z.cursor sn ++ (z.edits++arrivals).take (service-sn)

def phaseService (k : ℕ) (σ : List Op) (u cap r : ℕ) : ℕ :=
  if (phaseLength (prefixSize k σ u)+1)/2 ≤ r+1 then cap else 0

def deferredQueue (k : ℕ) (σ : List Op) (u cap : ℕ) : ℕ → DeferredQueue
  | 0 => ⟨0,[]⟩
  | r+1 => (deferredQueue k σ u cap r).next (snapshotJobs k (textAt σ u))
      (phaseService k σ u cap r) (releasedEdit σ[u+r]?)

end DynApproxIdx.Main


