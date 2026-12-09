-- Prove2me | Definitions.hex_13.hex_7f.Def_DynApproxIdx_Main_NamedFragmentLCE
-- name    : DynApproxIdx_Main_NamedFragmentLCE
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:16:26.377232+00:00
-- url     : https://prove2.me/theorems/137f5a00-11bb-51d5-b200-cbc0a322374b
-- title:
--   Named fragment key tables and binary suffix LCE
-- statement:
--   A shared finite symbol vocabulary encodes any two indexed strings into integer tables. Binary search computes the exact suffix LCP with at most ceil(log2(N+1)) comparisons. Every compared integer key has at most twice the parse height plus the top layer size entries. The vocabulary may be reused across any number of strings.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, context-independent substring covers used for comparisons of indexed text or pattern fragments.

import Definitions.hex_4c.hex_36.Def_DynApproxIdx_Main_IndexedFragmentKeys
import Definitions.hex_7e.hex_6f.Def_DynApproxIdx_Main_TerminalPrefixSearch
import Definitions.hex_57.hex_d5.Def_DynApproxIdx_Main_ErrataDivergence
namespace DynApproxIdx.Main.NamedFragmentLCE
open IndexedFragmentKeys TerminalPrefixSearch

abbrev Token := ℕ × ℕ
abbrev Piece := ℕ × ℕ × ℕ
structure NamedRow where
  cuts : FragmentOracleRow
  left : Array (Option Token)
  right : Array (Option Token)
structure NamedIndex where
  rows : List NamedRow
  top : Array ℕ

def tag (names : List ParseSymbol) (x : FragmentRow) : Token := (names.idxOf x.1,x.2)
def nameRow (names : List ParseSymbol) (r : Row) : NamedRow :=
  ⟨r.cuts,r.left.map (Option.map (tag names)),r.right.map (Option.map (tag names))⟩
def encode (names : List ParseSymbol) (idx : Index) : NamedIndex :=
  ⟨idx.rows.map (nameRow names),idx.top.map names.idxOf⟩
def rowSymbols (row : Row) := (row.left.toList++row.right.toList).filterMap (fun x => x.map Prod.fst)
def symbols (idx : Index) := idx.top.toList ++ idx.rows.flatMap rowSymbols

def clip (cap : ℕ) (r : Option Token) : Option Token := do
  let (x,n) ← r
  let z := min cap n
  if z=0 then none else some (x,z)
def arm (lv : ℕ) (r : Option Token) : List Piece := r.toList.map (fun x => (lv,x.1,x.2))
def keyAt (top : Array ℕ) (lv l r : ℕ) : List NamedRow → List Piece
  | [] => (top.extract l r).toList.map (fun x => (lv,x,1))
  | row::rows =>
    let L := clip (r-l) (row.left[l]?.join)
    let R := clip (r-l-(L.map Prod.snd).getD 0) (row.right[r]?.join)
    let x := row.cuts.lower[l]?.getD 0
    let y := row.cuts.upper[r]?.getD 0
    arm lv L ++ (if x<y then keyAt top (lv+1) x y rows else []) ++ arm lv R
def readKey (idx : NamedIndex) (l r : ℕ) := keyAt idx.top 0 l r idx.rows
def probe (a b : NamedIndex) (l r i : ℕ) := decide (readKey a l (l+i+1) ≠ readKey b r (r+i+1))

/-- The suffix LCE is the first failing prefix length minus one. The caller
provides the available length, and the final sentinel does not issue a probe. -/
def search (a b : NamedIndex) (l r N : ℕ) :=
  seek (Nat.clog 2 (N+1)) 0 N (probe a b l r)
end DynApproxIdx.Main.NamedFragmentLCE


