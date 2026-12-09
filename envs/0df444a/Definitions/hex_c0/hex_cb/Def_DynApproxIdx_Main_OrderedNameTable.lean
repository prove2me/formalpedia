-- Prove2me | Definitions.hex_c0.hex_cb.Def_DynApproxIdx_Main_OrderedNameTable
-- name    : DynApproxIdx_Main_OrderedNameTable
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:20:53.036484+00:00
-- url     : https://prove2.me/theorems/c0cbe903-5902-570c-8ac1-43a9c72a1ac4
-- title:
--   Persistent ordered three-word signature table
-- statement:
--   A measured two–three tree stores the last key of each subtree. Lookup descends at most one plus the binary logarithm of the number of records. Interning returns an existing identifier verbatim or adds a single record at the correct sorted rank. All earlier bindings persist, keys are ordered without duplicates, and the identifiers are a permutation of the population range.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, dictionary assignment of identifiers for parse nodes.

import Definitions.hex_b7.hex_a3.Def_DynApproxIdx_Main_MeasuredSequence
import Definitions.hex_94.hex_46.Def_DynApproxIdx_Main_SharedRecompression
namespace DynApproxIdx.Main.OrderedNameTable
open MeasuredSequence
/-- Fixed three-word dictionary keys distinguish the three signature constructors. -/
inductive Key where
  | letter (x : ℕ)
  | power (child arity : ℕ)
  | pair (left right : ℕ)
  deriving DecidableEq
def digits : Key → List ℕ
  | .letter x => [0,x,0]
  | .power x n => [1,x,n]
  | .pair x y => [2,x,y]
abbrev Entry := Key × ℕ
abbrev Measure := Option (List ℕ)
def orderOps : Ops Entry Measure := ⟨fun x => some (digits x.1),fun x y => y.or x⟩
abbrev Node := Tree Entry Measure
abbrev Table := Seq Entry Measure
def lastKey (e : List Entry) : Measure := e.getLast?.map (fun x => digits x.1)
def sorted (t : Table) := (flatten t).Pairwise (fun a b => digits a.1 < digits b.1)
structure Result where
  rank : ℕ
  found : Option ℕ
  visits : ℕ
def shift (n : ℕ) (r : Result) := {r with rank:=n+r.rank,visits:=1+r.visits}
def search (k : Key) : Node → Result
  | .leaf (x,i) _ => if digits x < digits k then ⟨1,none,1⟩ else ⟨0,if x=k then some i else none,1⟩
  | .two _ _ _ a b => if digits k ≤ a.measure.getD [] then shift 0 (search k a) else shift a.count (search k b)
  | .three _ _ _ a b c =>
    if digits k ≤ a.measure.getD [] then shift 0 (search k a)
    else if digits k ≤ b.measure.getD [] then shift a.count (search k b)
    else shift (a.count+b.count) (search k c)
def lookup (k : Key) : Table → Result
  | none => ⟨0,none,0⟩
  | some t => search k t
def count (t : Table) := (t.map Tree.count).getD 0
def intern (t : Table) (k : Key) : ℕ × Table :=
  let r := lookup k t
  match r.found with
  | some n => (n,t)
  | none => let n := count t; (n,splice orderOps t r.rank 0 (some (tip orderOps (k,n))))
def Names (t : Table) := (flatten t).map Prod.snd
def valid (t : Table) := Sound orderOps t ∧ sorted t ∧ (Names t).Perm (List.range (count t))
end DynApproxIdx.Main.OrderedNameTable


