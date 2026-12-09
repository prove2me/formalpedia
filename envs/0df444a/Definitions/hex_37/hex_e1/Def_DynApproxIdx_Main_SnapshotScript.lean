-- Prove2me | Definitions.hex_37.hex_e1.Def_DynApproxIdx_Main_SnapshotScript
-- name    : DynApproxIdx_Main_SnapshotScript
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T12:44:14.456775+00:00
-- url     : https://prove2.me/theorems/37e1eae5-8e68-5ef3-9e10-5da5598c03c6
-- title:
--   Padded snapshot scripts and FIFO replay of released edits
-- statement:
--   Load a snapshot by inserting its letters in order, pad with zeroes to the fixed scale, and erase the padding. A copy then replays all edits and begins serving queries once it becomes live. Consecutive phase boundaries determine the live and background scripts at each external operation. A FIFO queue records the completed jobs and waiting suffix of the background script after each service round. Script admissibility records the required phase history, active boundaries and host word width.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Rebuilding and Scheduling, lines 2231–2269. The tagged transcripts and list-valued queues make the specified procedure explicit.

import Definitions.hex_ad.hex_26.Def_DynApproxIdx_Main_ReplayWork

namespace DynApproxIdx.Main

/-- Load the letters from left to right, appending at successive positions. -/
def appendLetters (pos : ℕ) : List ℕ → List Op
  | [] => []
  | x :: xs => .ins pos x :: appendLetters (pos+1) xs

/-- Load the snapshot, append zero padding up to the initial scale, and remove it. -/
def snapshotScript (k : ℕ) (T : List ℕ) : List Op :=
  let pad := max T.length (2^k) - T.length
  appendLetters 0 (T ++ List.replicate pad 0) ++ List.replicate pad (.del T.length)

/-- Replay edits only before the switch, then serve every operation in order. -/
def keepsOp (live : Bool) : Op → Bool
  | .qry _ _ => live
  | _ => true

/-- Copy created at u and switched to live service at v, after r external rounds
from u. All histories are functions of the externally fixed input. -/
def copyScript (k : ℕ) (σ : List Op) (u v : ℕ) : ℕ → List Op
  | 0 => snapshotScript k (textAt σ u)
  | r+1 =>
    let τ := copyScript k σ u v r
    match σ[u+r]? with
    | some op => if keepsOp (decide (v ≤ u+r)) op then τ ++ [op] else τ
    | none => τ

/-- At external prefix i, the start of the live instance and the current phase boundary. -/
def phaseStarts (k : ℕ) (σ : List Op) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 =>
    let (u,v) := phaseStarts k σ i
    if v + phaseLength (prefixSize k σ v) ≤ i+1 then (v,i+1) else (u,v)

/-- Facts about all prefixes of a copy's history, including its initial loading. -/
structure ScriptFacts (k : ℕ) (σ : List Op) (u r : ℕ) (τ : List Op) : Prop where
  valid : ValidSeq τ
  loaded : prefixSize k σ u ≤ τ.length
  count : τ.length ≤ 2 * prefixSize k σ u + r
  inserts : ∀ i < prefixSize k σ u, ∃ a x, τ[i]? = some (.ins a x)
  state : textAt τ τ.length = textAt σ (u+r)
  sizes : ∀ i, prefixSize k σ u ≤ i → i ≤ τ.length →
    prefixSize k τ i = prefixSize k σ u ∨
      ∃ z, u ≤ z ∧ z ≤ u+r ∧ prefixSize k τ i = prefixSize k σ z
  lengthBound : ∀ i ≤ τ.length, (textAt τ i).length ≤ maxLen k σ
  wordBound : ∀ o ∈ τ, ∀ x ∈ o.words, x ≤ max (maxLen k σ) (maxWord σ)

end DynApproxIdx.Main

namespace DynApproxIdx.Main

/-- External phase boundaries and the simulated transcript, before proving its bounds. -/
structure ReplayScript where
  start : ℕ
  pivot : ℕ
  history : List Op
  tag : ℕ

/-- The initial live copy has its own lane. Each later live copy is the background
instance launched at the preceding phase boundary. -/
def liveScript (k : ℕ) (σ : List Op) (j : ℕ) : ReplayScript :=
  let (u,v) := phaseStarts k σ (j-1)
  ⟨u,v,copyScript k σ u v (j-u),if v = 0 then 0 else u+1⟩

/-- The background transcript lists the entire released workload through the
external operation, including the suffix that may still be waiting for service. -/
def backgroundScript (k : ℕ) (σ : List Op) (j : ℕ) : ReplayScript :=
  let v := (phaseStarts k σ (j-1)).2
  ⟨v,v,copyScript k σ v j (j-v),v+1⟩

/-- A script can be used as a scheduled copy at this external prefix and host width. -/
structure ScriptAdmissible (k : ℕ) (σ : List Op) (d w i : ℕ) (A : ReplayScript) : Prop where
  schedule : PhaseHistory k σ A.start A.pivot A.history
  activeFrom : A.start ≤ i
  activeUntil : i ≤ A.pivot + phaseLength (prefixSize k σ A.pivot)
  width : d * Nat.clog 2 (prefixSize k σ A.start + maxLen k A.history + maxWord A.history + 3) ≤ w

def ReplayScript.scheduled {k : ℕ} {σ : List Op} {d w i : ℕ} (A : ReplayScript)
    (h : ScriptAdmissible k σ d w i A) : ScheduledCopy k σ d w i :=
  ⟨A.start,A.pivot,A.history,h.schedule,h.activeFrom,h.activeUntil,h.width,A.tag⟩

/-- A background instance receives at most one edit after each external operation. -/
def releasedEdit : Option Op → List Op
  | some (.ins p x) => [.ins p x]
  | some (.del p) => [.del p]
  | _ => []

/-- The first list contains the completed jobs in FIFO order. The second contains
the waiting suffix. Snapshot loading and unpadding are ordinary jobs. -/
def replayQueues (k : ℕ) (σ : List Op) (u cap : ℕ) : ℕ → List Op × List Op
  | 0 => ([],snapshotScript k (textAt σ u))
  | r+1 =>
    let (done,waiting) := replayQueues k σ u cap r
    let arrivals := waiting ++ releasedEdit σ[u+r]?
    let q := phaseLength (prefixSize k σ u)
    let service := if (q+1)/2 ≤ r+1 then cap else 0
    (done ++ arrivals.take service,arrivals.drop service)

end DynApproxIdx.Main


