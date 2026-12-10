-- Prove2me | Definitions.hex_83.hex_68.Def_DynApproxIdx_Main_AbsoluteMajorityWindow
-- name    : DynApproxIdx_Main_AbsoluteMajorityWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:32:54.732452+00:00
-- url     : https://prove2.me/theorems/8368d99b-9953-55bb-88b9-b8a80f28586b
-- title:
--   Relate compact majority steps to absolute catalog positions
-- statement:
--   The majority step can use full stored keys and absolute binary-search positions while computing the exact suffix-window recurrence.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_23.hex_e4.Def_DynApproxIdx_Main_CompactMajorityReference

namespace DynApproxIdx.Main.AbsoluteMajorityWindow
open CompactMajorityReference ErrataDivergence TerminalPrefixSearch

def raw (keys : Array Word) (i : ℕ) := keys[i]?.getD []
def Valid (keys : Array Word) (v : Window) : Prop :=
  v.lo < v.hi ∧ v.hi ≤ keys.size ∧ ∃ stem : Word,stem.length=v.offset ∧ ∀i,v.lo ≤ i → i < v.hi → stem <+: raw keys i

def common (keys : Array Word) (v : Window) := lcp (raw keys v.lo) (raw keys (v.hi-1))
def median (v : Window) := v.lo+amount v/2
def sorted (keys : Array Word) : Prop :=
  ∀ i j,i ≤ j → j < keys.size → raw keys i ≤ raw keys j

def prefixTest (keys : Array Word) (strict : Bool) (p : Word) (i : ℕ) : Bool :=
  match keyCmp p (raw keys i) with
  | .lt => false
  | .gt => true
  | .eq => !strict

def search (keys : Array Word) (v : Window) (strict : Bool) (p : Word) :=
  seek (Nat.clog 2 (amount v+1)) v.lo (amount v) (prefixTest keys strict p)

def branch (keys : Array Word) (v : Window) : Branch :=
  let d:=common keys v
  let med:=raw keys (median v)
  if d < med.length then
    let pat:=med.take (d+1)
    let low:=search keys v false pat
    let high:=search keys v true pat
    let child:=if amount v < 2*(high.1-low.1) then some ⟨low.1,high.1,d+1⟩ else none
    ⟨d-v.offset,child,low.2.length+high.2.length⟩
  else ⟨d-v.offset,none,0⟩

def Spec : Prop :=
  (∀ keys v,Valid keys v → v.offset ≤ common keys v ∧ common keys v=v.offset+shared keys v) ∧
  ∀ keys v,sorted keys → Valid keys v →
    branch keys v=CompactMajorityReference.branch keys v ∧
    ∀ w,(branch keys v).next=some w → Valid keys w ∧ amount w < amount v

end DynApproxIdx.Main.AbsoluteMajorityWindow


