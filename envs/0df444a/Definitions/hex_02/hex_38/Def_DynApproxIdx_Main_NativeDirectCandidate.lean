-- Prove2me | Definitions.hex_02.hex_38.Def_DynApproxIdx_Main_NativeDirectCandidate
-- name    : DynApproxIdx_Main_NativeDirectCandidate
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T10:20:08.696771+00:00
-- url     : https://prove2.me/theorems/0238d38f-565f-58bf-a01b-828eff88fee3
-- title:
--   A clipped direct candidate lookup for interval reporting
-- statement:
--   For a single candidate text start, the word RAM rejects an insufficient remaining text window immediately, or calls the physical approximate matcher once with the clipped endpoint. It returns exactly the Boolean membership test used in indexed interval reporting, for every common naming of the two fragment indexes and each query kind. Setup and return cost at most five bounded commands, independent of how many other starts lie in the same window.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, direct testing of the starts near split and clipping boundaries.

import Definitions.hex_5c.hex_c1.Def_DynApproxIdx_Main_NativeApproximateStart
import Definitions.hex_53.hex_1d.Def_DynApproxIdx_Main_ReportingIntervals
namespace DynApproxIdx.Main.NativeDirectCandidate
open NativeLiteralSliceEqual NativeApproximateStart NativeApproximatePath NativeFragmentSplit RangeTree.RAM
open RangeTree.RAM.Expr (reg)
def clip := reg 63-(reg 63-(reg 20+reg 62+reg 60))
def beginJob := cmds [.set 19 0,.set 61 0,.set 63 (clip-reg 20)]
def program := Cmd.ifLt (reg 63) (reg 20+(reg 62-reg 60)) (.set 22 0)
  (.seq beginJob (.seq NativeApproximateStart.program (.set 22 (reg 6))))
def terminal (n a m k : ℕ) := min (a+m+k) n
def verdict (κ : QKind) (P T : List ℕ) (k a : ℕ) :=
  decide (a+(P.length-k) ≤ T.length ∧ 0<(ShortWindow.visit (ShortWindow.canEdit κ) (fun u v=>(reads P T u v,0)) k 0 a P.length (terminal T.length a P.length k-a)).score)
def args (s : NatState) (a m n k : ℕ) := s.mem 20=a ∧ s.mem 62=m ∧ s.mem 63=n ∧ s.mem 60=k

def NativeDirectSpec : Prop :=
  ∀ (R tmp da db ta tb k a : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (P T : List ℕ) (rs : List Round) (κ : QKind) (s : NatState),
    let edit:=ShortWindow.canEdit κ
    128 ≤ tmp → tmp+28<R → da<R → db<R → rs.length<R → k<R → a<R → P.length<R → T.length<R → paths edit k<R →
    Directory R tmp ta tb name inv s.mem da db (P.map ParseSymbol.letter) (T.map ParseSymbol.letter) rs →
    Anchor s da db tmp ta tb rs.length edit → args s a P.length T.length k →
    ∃ (cost : ℕ) (d : NatState),cost ≤ NativeApproximateStart.work P.length k rs edit+5 ∧ BEval R program s cost d ∧
      d.mem 22=(if verdict κ P T k a then 1 else 0) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j∉NativeApproximatePath.scratch → j≠22 → (j<tmp+10 ∨ tmp+28 ≤ j) → d.mem j=s.mem j

def IndexedDirectSpec : Prop :=
  ∀ (ops : List FragmentPass) (P T : List ℕ) (names : List ParseSymbol),
    let pi:=IndexedFragmentKeys.build (P.map ParseSymbol.letter) ops
    let ti:=IndexedFragmentKeys.build (T.map ParseSymbol.letter) ops
    (∀x∈NamedFragmentLCE.symbols pi,x∈names) → (∀x∈NamedFragmentLCE.symbols ti,x∈names) →
    ∀ (κ : QKind) (k a : ℕ),ReportingIntervals.direct κ (NamedFragmentLCE.encode names pi) (NamedFragmentLCE.encode names ti) P.length T.length k a=verdict κ P T k a
end DynApproxIdx.Main.NativeDirectCandidate


