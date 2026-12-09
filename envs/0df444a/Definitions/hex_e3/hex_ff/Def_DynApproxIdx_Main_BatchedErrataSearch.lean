-- Prove2me | Definitions.hex_e3.hex_ff.Def_DynApproxIdx_Main_BatchedErrataSearch
-- name    : DynApproxIdx_Main_BatchedErrataSearch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:06:29.480585+00:00
-- url     : https://prove2.me/theorems/e3ff4976-adef-55f2-ad62-70a1b414998a
-- title:
--   Whole-group search requests for a reference-path dictionary
-- statement:
--   An actual query routes whole dictionaries using the weighted hierarchy, first by depth of divergence from a reference word and then by next symbol. For every identifier the sum returned by the resulting whole-group requests equals its full prefix-edit search multiplicity. Groups are either reported directly, searched with one fewer edit, or searched at the original budget after a shared off-path symbol is consumed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, and the static k-errata construction of Cole, Gottlieb and Lewenstein (STOC 2004, Section 3).

import Definitions.hex_12.hex_2e.Def_DynApproxIdx_Main_StaticErrataBuckets

namespace DynApproxIdx.Main.BatchedErrata
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting GreedyPrefix

/-- All keys of a group are reported, or one whole precomputable dictionary is
searched. The unspent-budget call occurs only for a matching off-path child. -/
inductive Call
  | all (db : List Entry)
  | less (p : Word) (db : List Entry)
  | same (p : Word) (db : List Entry)

def value (f : Word → ℕ) (id : ℕ) (e : Entry) := if e.1=id then f e.2 else 0
def tally (f : Word → ℕ) (id : ℕ) (es : List Entry) := (es.map (value f id)).sum
def result (k id : ℕ) : Call → ℕ
  | .all db => tally (fun _ => 1) id db
  | .less p db => tally (reports k p) id db
  | .same p db => tally (reports (k+1) p) id db

def transform (f : Word → List Word) (db : List Entry) :=
  db.flatMap fun e => (f e.2).map fun w => (e.1,w)
def suffixes (d : ℕ) (db : List Entry) := db.map fun e => (e.1,e.2.drop d)
def tails (s : Word) : List Word := match s with | [] => [] | _::ss => [ss]
def nextKey (s : Word) : ℕ := match s with | [] => 0 | x::_ => x+1

/-- Payload of each routing handle. It can be prepared before the query. -/
def payloads (bs : List Bucket) (pieces : List Piece) :=
  pieces.map fun ref => grouped bs (members ref)

def early (r p : Word) (db : List Entry) := Call.less p (transform (copies r) db)
def late (r p : Word) (db : List Entry) : List Call :=
  if lcp r p=p.length then [.all db] else (patterns r p).map fun t => .less t db

/-- Three calls for subtrees diverging at the query's depth with a different
next symbol. Empty dictionary suffixes participate only in the first call. -/
def other (x : ℕ) (ps : Word) (db : List Entry) : List Call :=
  [.less ps db,.less (x::ps) (transform tails db),.less ps (transform tails db)]

def sameDepth (p : Word) (db : List Entry) : List Call :=
  match p with
  | [] => [.all db]
  | x::ps =>
    let bs := bins (fun e => nextKey e.2) db
    let r := splitAt bs (x+1)
    (payloads bs r.lower ++ payloads bs r.upper).flatMap (other x ps) ++
      (r.equal.toList.map fun i => .same ps (transform tails (contentsOf bs i.1)))

/-- The weighted depth and next-symbol partitions are finite dictionaries
depending only on the reference and the collection. -/
def batch (r p : Word) (db : List Entry) : List Call :=
  let d := lcp r p
  let bs := bins (fun e => lcp r e.2) db
  let h := splitAt bs d
  (payloads bs h.lower).map (early r p) ++
    (payloads bs h.upper).flatMap (late r p) ++
    h.equal.toList.flatMap (fun i => sameDepth (p.drop d) (suffixes i.1 (contentsOf bs i.1)))

end DynApproxIdx.Main.BatchedErrata


