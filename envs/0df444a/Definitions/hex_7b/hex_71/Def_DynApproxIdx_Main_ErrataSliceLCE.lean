-- Prove2me | Definitions.hex_7b.hex_71.Def_DynApproxIdx_Main_ErrataSliceLCE
-- name    : DynApproxIdx_Main_ErrataSliceLCE
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:18:03.925567+00:00
-- url     : https://prove2.me/theorems/7b71a84f-7243-5898-8631-29a5c93ba2ac
-- title:
--   Cursor scan for two lists of immutable text slices
-- statement:
--   A scan of any two valid lists of slices returns the exact LCP of their concatenations. It calls the constructive integer-key suffix comparator on the base documents at most the sum of the two slice counts. This includes empty and zero-length slices.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5 and 8, comparison operations for the modified patterns and dictionary strings of an errata tree.

import Definitions.hex_13.hex_7f.Def_DynApproxIdx_Main_NamedFragmentLCE
namespace DynApproxIdx.Main.ErrataSliceLCE
open ErrataDivergence IndexedFragmentKeys NamedFragmentLCE
structure Slice where
  doc : ℕ
  start : ℕ
  size : ℕ
def word (base : ℕ → Word) (s : Slice) := ((base s.doc).drop s.start).take s.size
def spell (base : ℕ → Word) (s : List Slice) := s.flatMap (word base)
def valid (base : ℕ → Word) (s : Slice) := s.start+s.size ≤ (base s.doc).length
def advance (s : Slice) (tail : List Slice) (n : ℕ) :=
  if n=s.size then tail else ⟨s.doc,s.start+n,s.size-n⟩::tail
/-- Each comparison either finds the mismatch or exhausts a slice. -/
def scan (compare : Slice → Slice → ℕ) : ℕ → List Slice → List Slice → ℕ × ℕ
  | fuel+1, x::xs, y::ys =>
    let n := min x.size y.size
    let d := compare x y
    if d<n then (d,1) else
      let z := scan compare fuel (advance x xs n) (advance y ys n)
      (n+z.1,1+z.2)
  | _,_,_ => (0,0)
def indexOf (ops : List FragmentPass) (names : List ParseSymbol) (base : ℕ → Word) (i : ℕ) :=
  encode names (build ((base i).map ParseSymbol.letter) ops)
def compareAt (idx : ℕ → NamedIndex) (lengths : ℕ → ℕ) (s t : Slice) :=
  (search (idx s.doc) (idx t.doc) s.start t.start
    (min (lengths s.doc-s.start) (lengths t.doc-t.start))).1
end DynApproxIdx.Main.ErrataSliceLCE


