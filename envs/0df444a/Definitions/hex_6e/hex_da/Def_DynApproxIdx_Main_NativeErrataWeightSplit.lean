-- Prove2me | Definitions.hex_6e.hex_da.Def_DynApproxIdx_Main_NativeErrataWeightSplit
-- name    : DynApproxIdx_Main_NativeErrataWeightSplit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:32:58.095867+00:00
-- url     : https://prove2.me/theorems/6eda3f51-568e-5be3-b685-8e750b0bb81a
-- title:
--   Search a physical errata bucket interval by cumulative weight
-- statement:
--   Binary search reads bucket starts and lengths directly. For a weight position within the interval it returns the unique crossing rank, preserves the bucket array, and agrees with the abstract weighted split.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Static errata terminal catalogs and weighted group routing.

import Definitions.hex_a4.hex_6b.Def_DynApproxIdx_Main_NativeErrataBuckets
import Definitions.hex_44.hex_2b.Def_DynApproxIdx_Main_NativeTerminalBisect

namespace DynApproxIdx.Main.NativeErrataWeightSplit
open RangeTree.RAM NativeNumericFormation WeightedGroups
open RangeTree.RAM.Expr (reg)

def prefixWeight (start : ℕ) (bs : List Item) (i : ℕ) := start+mass (bs.take i)
def field (j : ℕ) : Expr := reg 3+3*reg 62+.lit j
def ending : Expr := .load (field 1)+.load (field 2)
def compareRun := Cmd.ifLt (reg 4) ending (.set 22 1) (.set 22 0)
def program := NativeTerminalBisect.seek compareRun

def Held (j : ℕ) := j≠22 ∧ NativeTerminalBisect.untouchedRegister j

def Ready (table start q : ℕ) (bs : List Item) (s : NatState) :=
  s.mem 3=table ∧ s.mem 4=q ∧ wordsAt s.mem table (NativeErrataBuckets.records start bs)

def Spec := (∀ (σ table start q lo width : ℕ) (bs : List Item) (s : NatState),
    128≤table → table+3*bs.length < cap σ → prefixWeight start bs bs.length < cap σ → q<cap σ →
    lo+width≤bs.length → prefixWeight start bs lo≤q → q < prefixWeight start bs (lo+width) →
    Ready table start q bs s → s.mem 60=lo → s.mem 61=width →
    ∃ (cost rank : ℕ) (d : NatState),cost ≤ 1+8*Nat.clog 2 (width+1) ∧ BEval (cap σ) program s cost d ∧
      lo≤rank ∧ rank < lo+width ∧ prefixWeight start bs rank≤q ∧ q < prefixWeight start bs (rank+1) ∧
      d.mem 60=rank ∧ d.mem 61=0 ∧ Ready table start q bs d ∧ d.input=s.input ∧ d.output=s.output ∧ ∀j,Held j → d.mem j=s.mem j) ∧
  program.room ∧ (∀ (bs : List Item) (i q : ℕ) (hi : i<bs.length),
    mass (bs.take i)≤q → q < mass (bs.take (i+1)) →
    split bs q=(bs.take i,some bs[i],bs.drop (i+1))) ∧
  ∀ (m : ℕ→ℕ) (table start : ℕ) (bs : List Item) (i : ℕ) (hi : i < bs.length),
    wordsAt m table (NativeErrataBuckets.records start bs) →
    m (table+3*i)=bs[i].1 ∧ m (table+3*i+1)=prefixWeight start bs i ∧
      m (table+3*i+2)=bs[i].2 ∧ prefixWeight start bs (i+1)=prefixWeight start bs i+bs[i].2
end DynApproxIdx.Main.NativeErrataWeightSplit


