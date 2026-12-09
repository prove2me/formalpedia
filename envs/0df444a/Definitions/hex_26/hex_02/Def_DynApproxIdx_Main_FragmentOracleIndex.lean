-- Prove2me | Definitions.hex_26.hex_02.Def_DynApproxIdx_Main_FragmentOracleIndex
-- name    : DynApproxIdx_Main_FragmentOracleIndex
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:10:10.177724+00:00
-- url     : https://prove2.me/theorems/2602244e-bd12-5493-a874-e33c8aa46ed7
-- title:
--   Scanned endpoint arrays for the intrinsic fragment-level oracle
-- statement:
--   One lower and one upper endpoint array per compression pass, exact scalar lookup through nested layers, and the three single-pass scans computing the arrays from adjacent canonical symbol and half-partition tests.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5 and 7, Lemma 7.14: computing the intrinsic fragment-level oracle supplied to the balanced monotone range decomposition of the query pattern.

import Definitions.hex_5c.hex_95.Def_DynApproxIdx_Main_PatternSplitNodes

namespace DynApproxIdx.Main

/-- Number of raw symbols withheld at the chosen end in one compression pass. -/
def fragmentHold (op : FragmentPass) (rev : Bool) (s : List ParseSymbol) :=
  (rowTokens (clipFragmentEnd op rev s).1).length

/-- Compressed prefix lengths of the respective absolute raw cuts in the
whole parse layer. Each endpoint can be tabulated independently. -/
def lookupLeftCut (op : FragmentPass) (s : List ParseSymbol) (l : ℕ) :=
  (op.apply (s.take (l + fragmentHold op false (s.drop l)))).length

def lookupRightCut (op : FragmentPass) (s : List ParseSymbol) (r : ℕ) :=
  (op.apply (s.take (r - fragmentHold op true (s.take r).reverse))).length

structure FragmentOracleRow where
  lower : Array ℕ
  upper : Array ℕ

def makeFragmentOracleRow (op : FragmentPass) (s : List ParseSymbol) : FragmentOracleRow where
  lower := Array.ofFn (fun (i : Fin (s.length+1)) => lookupLeftCut op s i.val)
  upper := Array.ofFn (fun (i : Fin (s.length+1)) => lookupRightCut op s i.val)

def makeFragmentOracleIndex (s : List ParseSymbol) : List FragmentPass → List FragmentOracleRow
  | [] => []
  | op::ops => makeFragmentOracleRow op s :: makeFragmentOracleIndex (op.apply s) ops

/-- Each visited layer reads two stored entries. A successful strict
comparison advances to the interval in the next layer. -/
def indexedFragmentLevel : List FragmentOracleRow → ℕ → ℕ → ℕ
  | [],_,_ => 0
  | row::rows,l,r =>
    let x := row.lower[l]?.getD 0
    let y := row.upper[r]?.getD 0
    if x < y then 1 + indexedFragmentLevel rows x y else 0

/-- The extra parent contributed by a new token depends only on the preceding
symbol. A run edge or a half-pass pair contributes zero. -/
def fragmentChildStep (op : FragmentPass) (prev : Option ParseSymbol) (x : ParseSymbol) : ℕ :=
  match prev with
  | none => 1
  | some y => match op with
    | .runs => if y=x then 0 else 1
    | .half L => if y∈L ∧ x∉L then 0 else 1

/-- One forward scan gives the compressed length of every raw prefix. -/
def fragmentPrefixScan (op : FragmentPass) (prev : Option ParseSymbol) (n : ℕ) :
    List ParseSymbol → List ℕ
  | [] => [n]
  | x::xs => n :: fragmentPrefixScan op (some x) (n+fragmentChildStep op prev x) xs

/-- A scan from the tail tabulates all leading withheld lengths. Running it
on the reversed input gives all corresponding right-end lengths. -/
def fragmentHoldScan (op : FragmentPass) (rev : Bool) : List ParseSymbol → List ℕ
  | [] => [0]
  | x::xs =>
    let t := fragmentHoldScan op rev xs
    let n := match op with
      | .runs => if xs.head?=some x then t.headD 0 + 1 else 1
      | .half L => if (if rev then decide (x∈L) else decide (x∉L)) then 1 else 0
    n :: t

/-- Three scans and two fixed-size arrays. Each output entry then uses two
constant-time array reads. No substring is reconstructed by this builder. -/
def scanFragmentOracleRow (op : FragmentPass) (s : List ParseSymbol) : FragmentOracleRow :=
  let P := (fragmentPrefixScan op none 0 s).toArray
  let L := (fragmentHoldScan op false s).toArray
  let R := (fragmentHoldScan op true s.reverse).toArray
  { lower := Array.ofFn (fun (i : Fin (s.length+1)) => P[i.val + L[i.val]?.getD 0]?.getD 0),
    upper := Array.ofFn (fun (i : Fin (s.length+1)) => P[i.val - R[s.length-i.val]?.getD 0]?.getD 0) }

end DynApproxIdx.Main


