-- Prove2me | Definitions.hex_83.hex_e7.Def_DynApproxIdx_Main_NativeLexPrefixOrder
-- name    : DynApproxIdx_Main_NativeLexPrefixOrder
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:35:10.740427+00:00
-- url     : https://prove2.me/theorems/83e7f674-3f2c-5b0b-a290-3ebf579fd5c5
-- title:
--   Compare a chosen prefix of a stored catalog key
-- statement:
--   An ordinary full-key comparison and its LCP also decide either bound for a truncated prefix, with two extra source commands.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_5e.hex_8f.Def_DynApproxIdx_Main_NativeLexCatalogOrder

namespace DynApproxIdx.Main.NativeLexPrefixOrder
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key Input WorkLayout writes)
open NativeRopePrefix (value saved)

def finish := Cmd.ifLt (reg 23) (value 14) .skip (.set 22 (value 15))
def program (back : Bool) := Cmd.seq (NativeLexCatalogOrder.program back) finish

def prefixBit (strict : Bool) (a b : List ℕ) (n : ℕ) :=
  if n ≤ ErrataDivergence.lcp a b then !strict else decide (a ≤ b)

def Spec : Prop :=
  (∀ (strict : Bool) (a b : List ℕ) (n : ℕ),n ≤ a.length →
    prefixBit strict a b n=NativeAnchorKeyCompare.testKey strict (a.take n) b) ∧
  (∀ (back strict : Bool) (σ g h q l r bound depth n : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
      (x y : Key) (s : NatState),
    Input back (cap σ) g l r x y s → WorkLayout back σ g h q bound depth name inv x y s →
    g+16 < cap σ → saved g h q (g+14) → saved g h q (g+15) → n ≤ (x.text back).length →
    s.mem (g+14)=n → s.mem (g+15)=(if strict then 0 else 1) →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 23+(bound+4)*(x.slices.length+y.slices.length) ∧
      BEval (cap σ) (program back) s cost d ∧
      d.mem 22=(if NativeAnchorKeyCompare.testKey strict ((x.text back).take n) (y.text back) then 1 else 0) ∧
      d.mem 23=ErrataDivergence.lcp (x.text back) (y.text back) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠22 → saved g h q j → j∉writes g → d.mem j=s.mem j) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeLexPrefixOrder


