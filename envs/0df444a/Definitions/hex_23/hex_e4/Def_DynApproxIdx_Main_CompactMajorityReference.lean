-- Prove2me | Definitions.hex_23.hex_e4.Def_DynApproxIdx_Main_CompactMajorityReference
-- name    : DynApproxIdx_Main_CompactMajorityReference
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:27:46.560401+00:00
-- url     : https://prove2.me/theorems/23e49e5b-2332-525a-845c-7b2b16f6ea97
-- title:
--   Compact-trie majority descent on rank windows
-- statement:
--   A search of the sorted array returns one existing dictionary row and prefix length whose spelling is exactly the public majority reference. For n rows the construction uses at most n(1+2 ceil(log2(n+1))) endpoint LCP or binary-search probes. It performs no iteration over a long common edge.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, reference paths for heavy-light errata trees.

import Definitions.hex_2c.hex_f9.Def_DynApproxIdx_Main_MedianReference
namespace DynApproxIdx.Main.CompactMajorityReference
open ErrataDivergence MajorityReference TerminalPrefixSearch
structure Window where
  lo : ℕ
  hi : ℕ
  offset : ℕ
def amount (v : Window) := v.hi-v.lo
def atKey (keys : Array Word) (v : Window) (j : ℕ) := (keys[v.lo+j]?.getD []).drop v.offset
def words (keys : Array Word) (v : Window) := List.ofFn (fun j : Fin (amount v) => atKey keys v j)
def shared (keys : Array Word) (v : Window) := lcp (atKey keys v 0) (atKey keys v (amount v-1))
def probe (keys : Array Word) (v : Window) (strict : Bool) (p : Word) (j : ℕ) : Bool :=
  match keyCmp p (if j < amount v then atKey keys v j else []) with
  | .lt => false
  | .gt => true
  | .eq => !strict
def bounds (keys : Array Word) (v : Window) (p : Word) (strict : Bool) :=
  seek (Nat.clog 2 (amount v+1)) 0 (amount v) (probe keys v strict p)
structure Branch where
  common : ℕ
  next : Option Window
  probes : ℕ
def branch (keys : Array Word) (v : Window) : Branch :=
  let d := shared keys v
  let med := atKey keys v (amount v/2)
  if d < med.length then
    let stem := med.take (d+1)
    let a := bounds keys v stem false
    let b := bounds keys v stem true
    let child := if amount v < 2*(b.1-a.1) then some ⟨v.lo+a.1,v.lo+b.1,v.offset+d+1⟩ else none
    ⟨d,child,a.2.length+b.2.length⟩
  else ⟨d,none,0⟩
/-- Return a representative row and its retained absolute prefix length. -/
def find (keys : Array Word) : ℕ → Window → (ℕ × ℕ) × ℕ
  | 0,v => ((v.lo,v.offset),0)
  | f+1,v =>
    let step := branch keys v
    match step.next with
    | none => ((v.lo,v.offset+step.common),1+step.probes)
    | some child =>
      let result := find keys f child
      (result.1,1+step.probes+result.2)
end DynApproxIdx.Main.CompactMajorityReference


