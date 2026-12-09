-- Prove2me | Definitions.hex_4c.hex_36.Def_DynApproxIdx_Main_IndexedFragmentKeys
-- name    : DynApproxIdx_Main_IndexedFragmentKeys
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:11:37.496174+00:00
-- url     : https://prove2.me/theorems/4c36ccdc-c977-5e1b-aac1-de19e8920215
-- title:
--   Indexed canonical fragment-key arrays and scan builder
-- statement:
--   With two stored edge descriptors and two parent endpoints per position and pass, indexed substring extraction returns exactly the public context-independent cover. Its key has at most 2h plus the final layer size entries. The arrays have at most n+4(n+1)h entries, and all four arrays are produced by scans, with no suffix re-parsing needed in the builder.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, context-insensitive recompression decomposition for substring comparisons.

import Definitions.hex_26.hex_02.Def_DynApproxIdx_Main_FragmentOracleIndex

namespace DynApproxIdx.Main.IndexedFragmentKeys

/-- Prefix/suffix endpoint records for retrieving the context-independent pieces,
in addition to the two arrays of parent-layer endpoint indices. -/
structure Row where
  cuts : FragmentOracleRow
  left : Array (Option FragmentRow)
  right : Array (Option FragmentRow)

def makeRow (op : FragmentPass) (s : List ParseSymbol) : Row :=
  ⟨makeFragmentOracleRow op s,
   Array.ofFn (fun i : Fin (s.length+1) => (clipFragmentEnd op false (s.drop i)).1),
   Array.ofFn (fun i : Fin (s.length+1) => (clipFragmentEnd op true (s.take i).reverse).1)⟩

def descriptor (x : Option ParseSymbol) (n : ℕ) : Option FragmentRow :=
  if n=0 then none else x.map (fun v => (v,n))

/-- The two descriptor arrays can be built from two scans of the token array.
The endpoint arrays use the certified linear-scan constructor. -/
def scanRow (op : FragmentPass) (s : List ParseSymbol) : Row :=
  let fw := (fragmentHoldScan op false s).toArray
  let back := (fragmentHoldScan op true s.reverse).toArray
  let sym := s.toArray
  let rev := s.reverse.toArray
  ⟨scanFragmentOracleRow op s,
   Array.ofFn (fun i : Fin (s.length+1) => descriptor sym[i.val]? (fw[i.val]?.getD 0)),
   Array.ofFn (fun i : Fin (s.length+1) => descriptor rev[s.length-i.val]? (back[s.length-i.val]?.getD 0))⟩

structure Index where
  rows : List Row
  top : Array ParseSymbol

def build (s : List ParseSymbol) : List FragmentPass → Index
  | [] => ⟨[],s.toArray⟩
  | f::fs => let z := build (f.apply s) fs; ⟨makeRow f s::z.rows,z.top⟩

def arity (r : Option FragmentRow) := (r.map Prod.snd).getD 0

def trim (cap : ℕ) (r : Option FragmentRow) : Option FragmentRow := do
  let (x,n) ← r
  let k := min cap n
  if k=0 then none else some (x,k)

/-- Fetch at most two edge records at each visited layer. Left and right fragments
are trimmed in that order, including when both cuts lie in the same run. -/
def keyFrom (top : Array ParseSymbol) (level : ℕ) (l r : ℕ) : List Row → List FragmentPiece
  | [] => (top.extract l r).toList.map (fun x => ⟨level,x,1⟩)
  | row::rows =>
    let L := trim (r-l) (row.left[l]?.join)
    let R := trim (r-l-arity L) (row.right[r]?.join)
    let x := row.cuts.lower[l]?.getD 0
    let y := row.cuts.upper[r]?.getD 0
    edgePiece level L ++ (if x<y then keyFrom top (level+1) x y rows else []) ++ edgePiece level R

def key (z : Index) (l r : ℕ) := keyFrom z.top 0 l r z.rows

def topLayer (s : List ParseSymbol) : List FragmentPass → List ParseSymbol
  | [] => s
  | op::ops => topLayer (op.apply s) ops

def cells (z : Index) := z.top.size + (z.rows.map (fun row => row.left.size+row.right.size+row.cuts.lower.size+row.cuts.upper.size)).sum

end DynApproxIdx.Main.IndexedFragmentKeys


