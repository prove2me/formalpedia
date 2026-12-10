-- Prove2me | Definitions.hex_1b.hex_e9.Def_DynApproxIdx_Main_OnlineParseTranscript
-- name    : DynApproxIdx_Main_OnlineParseTranscript
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T09:31:26.581571+00:00
-- url     : https://prove2.me/theorems/1be9f3ad-f7ec-5ca5-b776-804977862f5e
-- title:
--   Chronological requests of the recompression algorithm on the RAM word tape
-- statement:
--   Parse a sequence of requested words one at a time. At each round, scan only the run-compressed word and consult the cached side for its round and canonical identifier. The resulting decision trace requests at most the round count times the sum of input lengths. For every fixed choice of bits it gives exactly the simultaneous forest parse. For any requested words drawn, with any multiplicities and in any order, from the workload family, the probability on the actual word tape that any word is unfinished after the prescribed logarithmic number of rounds is at most the inverse scale to the requested power.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5 and Appendix B, consistent randomized partitions across the parse of an oblivious workload.

import Definitions.hex_25.hex_66.Def_DynApproxIdx_Main_ForestPartitionTape
namespace DynApproxIdx.Main.OnlineParseTranscript
open DeferredParseSides ForestPartitionTape

inductive Reads (α β : Type) where
  | ret (result : β)
  | ask (key : α) (no yes : Reads α β)

def Reads.bind {α β γ} (m : Reads α β) (f : β→Reads α γ) : Reads α γ :=
  match m with
  | .ret x => f x
  | .ask k p q => .ask k (p.bind f) (q.bind f)
def Reads.plan {α β} : Reads α β → Plan α
  | .ret _ => .stop
  | .ask k p q => .ask k p.plan q.plan
def Reads.eval {α β} (env : World α) : Reads α β → β
  | .ret x => x
  | .ask k p q => if env k then q.eval env else p.eval env
def Reads.finish {α β} : Reads α β → Transcript α → β
  | .ret x,_ => x
  | .ask _ p q,log => if log.head?.any Prod.snd then q.finish log.tail else p.finish log.tail

/-- Scan only the actual run-level sequence of this word. Repeated identifiers
request the same labelled bit and are therefore served from the cache. -/
def scan {α} (U : Finset ParseSymbol) (label : ↥U→α) : List ParseSymbol → Reads α (Finset ParseSymbol)
  | [] => .ret ∅
  | x::xs =>
    let rest:=scan U label xs
    if h:x∈U then .ask (label ⟨x,h⟩) rest (rest.bind fun side=>.ret (insert x side)) else rest

def parse {α} (U : Finset ParseSymbol) : (r:ℕ) → (Fin r → ↥U → α) → List ParseSymbol → Reads α (List ParseSymbol)
  | 0,_,xs => .ret xs
  | r+1,label,xs =>
    let runs:=runLevel xs
    (scan U (label 0) runs).bind fun side=>parse U r (fun i=>label i.succ) (halfLevel side runs)

def keyed (U : Finset ParseSymbol) (r : ℕ) (xs : List ParseSymbol) :=
  parse U r (fun i x=>(i,x)) xs

/-- Process the listed words in chronological order. Each invocation starts
at round zero and retains the shared cache of round-indexed identifiers. -/
def batch (U : Finset ParseSymbol) (r : ℕ) : ParseForest → Reads (Fin r × ↥U) ParseForest
  | [] => .ret []
  | x::xs => (keyed U r x).bind fun y=>(batch U r xs).bind fun ys=>.ret (y::ys)

/-- The actual low bits are consumed only on a first request. The final
sequence comes from following the observed answers through the local parse. -/
def fromTape {α β : Type} [DecidableEq α] {w n : ℕ} (addr : Fin n→ℕ) (p : Reads α β) (ω : ℕ→BitVec w) : β :=
  p.finish (execute p.plan (fun _=>none) (List.ofFn (PhysicalParseCoins.bits addr ω)))

end DynApproxIdx.Main.OnlineParseTranscript


