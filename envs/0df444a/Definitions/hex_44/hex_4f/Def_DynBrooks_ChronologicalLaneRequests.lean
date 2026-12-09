-- Prove2me | Definitions.hex_44.hex_4f.Def_DynBrooks_ChronologicalLaneRequests
-- name    : DynBrooks_ChronologicalLaneRequests
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:14:31.715103+00:00
-- url     : https://prove2.me/theorems/444f410d-d0e2-58e6-a67a-1fb2b66858f8
-- title:
--   Partial deterministic lane requests and chronological tapes
-- statement:
--   A simulator either reaches a coin instruction for some virtual copy or makes no further request. A ghost cursor counts how often each copy has requested randomness. Pairing its lane identifier with this counter defines the chronological request, even if a silent computation diverges.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Adaptive randomness in the two concurrent copies.

import Definitions.hex_da.hex_8a.Def_DynBrooks_PartialCoinTrace

namespace DynBrooks

/-- A deterministic simulator has arrived at a source coin instruction on this
lane. Supplying the chronological word resumes it. A None in the outer oracle
means no further request is reached, including a finite stop or silent divergence. -/
structure LaneCall (S : Type) (w : ℕ) where
  lane : ℕ
  resume : BitVec w → S

abbrev LaneOracle (S : Type) (w : ℕ) := S → Option (LaneCall S w)

/-- The counters are verification state: no physical register holds the global
phase label or the unbounded count of past coin operations on a lane. -/
structure LaneCursor (S : Type) where
  state : S
  seen : ℕ → ℕ

def LaneCursor.initial {S : Type} (s : S) : LaneCursor S := ⟨s,fun _ => 0⟩

def LaneCursor.key {S : Type} {w : ℕ} (q : LaneCall S w) (s : LaneCursor S) : ℕ :=
  Nat.pair q.lane (s.seen q.lane)

def LaneCursor.feed {S : Type} {w : ℕ} (s : LaneCursor S) (q : LaneCall S w)
    (x : BitVec w) : LaneCursor S :=
  ⟨q.resume x,Function.update s.seen q.lane (s.seen q.lane+1)⟩

def laneSupply {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : LaneCursor S) (x : BitVec w) : LaneCursor S :=
  match ask s.state with
  | none => s
  | some q => s.feed q x

def lanePrefix {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S)
    (words : List (BitVec w)) : LaneCursor S := words.foldl (laneSupply ask) (.initial s)

def chronologicalLanes {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S) (ω : ℕ → BitVec w) :
    ℕ → LaneCursor S
  | 0 => .initial s
  | r+1 => laneSupply ask (chronologicalLanes ask s ω r) (ω r)

def virtualLanes {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S) (v : ℕ → BitVec w) :
    ℕ → LaneCursor S
  | 0 => .initial s
  | r+1 =>
    let z := virtualLanes ask s v r
    match ask z.state with
    | none => z
    | some q => z.feed q (v (z.key q))

def pairedLaneDemand {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S) : CoinDemand w :=
  fun _ words =>
    let st := lanePrefix ask s (List.ofFn words)
    (ask st.state).map fun q => st.key q

end DynBrooks


