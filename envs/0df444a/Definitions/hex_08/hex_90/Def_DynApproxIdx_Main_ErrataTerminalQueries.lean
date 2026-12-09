-- Prove2me | Definitions.hex_08.hex_90.Def_DynApproxIdx_Main_ErrataTerminalQueries
-- name    : DynApproxIdx_Main_ErrataTerminalQueries
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:09:45.780022+00:00
-- url     : https://prove2.me/theorems/0890a011-dd8c-5979-916c-8dd8e66199ec
-- title:
--   Recursive grouped errata search with explicit terminal slices
-- statement:
--   An explicit recursively grouped prefix-edit query returns a list of half-open terminal rank intervals. An identifier appears in their projected output exactly when a dictionary entry with that identifier has a prefix within the given edit distance. For a unique identifier its multiplicity is at most 3^k. For arbitrary repeated identifiers it is at most their input multiplicity times 3^k. This theorem concerns semantic correctness and output multiplicity.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2 (terminal-range correctness and multiplicity for edits).

import Definitions.hex_e3.hex_ff.Def_DynApproxIdx_Main_BatchedErrataSearch
import Definitions.hex_7e.hex_6f.Def_DynApproxIdx_Main_TerminalPrefixSearch

namespace DynApproxIdx.Main.ErrataQueries
open ErrataDivergence ErrataBuckets BatchedErrata TerminalPrefixSearch

/-- A terminal rank interval, with the exact catalog that owns it. Both endpoints
are zero-based; the upper endpoint is excluded. -/
structure Slice where
  catalog : List Entry
  lo : ℕ
  hi : ℕ

def output (s : Slice) : List ℕ := ((s.catalog.drop s.lo).take (s.hi-s.lo)).map Prod.fst

def base (p : Word) (db : List Entry) : Slice :=
  let sorted := db.mergeSort fun x y => x.2 ≤ y.2
  let keys := sorted.map Prod.snd
  ⟨sorted,(run false p keys).1,(run true p keys).1⟩

def entire (db : List Entry) : Slice := ⟨db,0,db.length⟩

/-- Follow same-budget calls one consumed pattern symbol at a time. At smaller
budgets invoke the previously constructed search routine. -/
def layer (lower : Word → List Entry → List Slice) : ℕ → Word → List Entry → List Slice
  | 0,_,db => [entire db]
  | f+1,p,db =>
    let ref := MajorityReference.heavy (db.map Prod.snd)
    (batch ref p db).flatMap fun c => match c with
      | .all xs => [entire xs]
      | .less q xs => lower q xs
      | .same q xs => layer lower f q xs

def locate : ℕ → Word → List Entry → List Slice
  | 0,p,db => [base p db]
  | k+1,p,db => layer (locate k) p.length p db
end DynApproxIdx.Main.ErrataQueries


