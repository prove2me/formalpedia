-- Prove2me | Definitions.hex_00.hex_00.Def_DynApproxIdx_Main_NativeFringeEdgeQuery
-- name    : DynApproxIdx_Main_NativeFringeEdgeQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T15:20:37.228641+00:00
-- url     : https://prove2.me/theorems/00006293-277f-5628-83cf-735f1fb66c69
-- title:
--   Clipped coordinate recovery directly from two bounded fringes
-- statement:
--   The word RAM assembles a clipped substring's run tree and enumerates its boundary anchors even when the new tree is unbalanced. From the global tree, the middle row range and the two bounded fringe buffers it writes exactly the clipped coordinates in order. The proof bounds both execution time and allocated words in terms of global tree height, parse depth, reach and child radius.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, constructing the physical boundary-anchor array for an interval lookup.

import Definitions.hex_b7.hex_e1.Def_DynApproxIdx_Main_NativeAnchorFringeAssembly
namespace DynApproxIdx.Main.NativeFringeEdgeQuery
open MeasuredAnchorRAMLookup NativeAnchorRowSplit NativeAnchorEdgeBands NativeAnchorFringeAssembly RangeTree.RAM
open RangeTree.RAM.Expr (reg)
def read (t : Part) (q : ℕ) : IndexedAnchorRows.Reading := match t with
  | none=>(0,0,0)
  | some tree=>let x:=choose .rows .letters 0 q tree;(x.skipped,x.item.first,x.item.second)
def edges (tree : Part) (d r a : ℕ) :=
  (AnchorCatalog.offsets (tally .rows tree) (d+r)).flatMap (fun q=>rowCells (read tree q) a)
def RawSpec : Prop := ∀ (R base root d r a : ℕ) (tree : Part) (s : NatState),
  128 ≤ base → base+capacity d r a<R → root<R → d+r<R → a<R → tally .rows tree<R →
  s.mem 31=base → s.mem 32=root → s.mem 33=a → s.mem 34=d+r → s.mem 35=tally .rows tree →
  placedPart R base s.mem root tree →
  ∃ k t,k ≤ cost d r a (depth tree) ∧ BEval R collect s k t ∧ Emits outerRegs base s (edges tree d r a) t
def ExactSpec : Prop := ∀ (word : List ParseSymbol) (tree : Part) (d r a : ℕ),
  flat tree=(pack (parseRuns word)).map payload →
  edges tree d r a=ClippedAnchor.centers word d a r ∧ (edges tree d r a).length ≤ capacity d r a
def init := cmds [.set 32 (reg 53),.set 31 (reg 36),.set 33 (reg 42),.set 34 (reg 43),
  .ifLt 0 (reg 32) (.set 35 (.load (reg 32+6))) (.set 35 0)]
def program := Cmd.seq NativeAnchorFringeAssembly.program (.seq init collect)
def regs : Finset ℕ := NativeAnchorFringeAssembly.regs ∪ outerRegs ∪ {31,32,33,34,35}
def runCost (j : NativeAnchorFringeAssembly.Job) (d r a : ℕ) := j.ticks+6+cost d r a (depth j.tree)
def DataSpec : Prop := ∀ (R base d r a : ℕ) (j : NativeAnchorFringeAssembly.Job) (s : NatState),
  NativeAnchorFringeAssembly.Ready R j s → j.top+j.cells ≤ base → base+capacity d r a<R → d+r<R → a<R →
  s.mem 36=base → s.mem 42=a → s.mem 43=d+r →
  ∃ k n t,k ≤ runCost j d r a ∧ n ≤ j.cells ∧ BEval R program s k t ∧
    t.mem 6=j.top+n ∧ t.mem 31=base+(edges j.tree d r a).length ∧
    (∀ i (h:i<(edges j.tree d r a).length),t.mem (base+i)=(edges j.tree d r a)[i]) ∧
    t.input=s.input ∧ t.output=s.output ∧
    ∀ x,x∉regs → (x<j.top ∨ j.top+n ≤ x) → (x<base ∨ base+(edges j.tree d r a).length ≤ x) → t.mem x=s.mem x
def LinkedSpec : Prop := ∀ (word : List ParseSymbol) (ops : List FragmentPass) (lo hi : ℕ),lo ≤ hi → hi ≤ word.length →
    let top:=IndexedFragmentKeys.topLayer word ops
    let part:=IndexedFragmentKeys.topLayer (layerSlice word lo hi) ops
    let v:=SubstringFringeView.rowView (IndexedFragmentKeys.makeRow .runs top) (SubstringFringeView.sliceView word ops lo hi).1
    ∀ (σ w base reach alpha : ℕ) (j : NativeAnchorFringeAssembly.Job) (s : NatState),
      NativeAnchorFringeAssembly.Ready (cap σ) j s → j.top+j.cells ≤ base → base+capacity ops.length reach alpha<cap σ →
      ops.length+reach<cap σ → alpha<cap σ → s.mem 36=base → s.mem 42=alpha → s.mem 43=ops.length+reach →
      flat j.globalTree=(pack (parseRuns top)).map payload → j.lo=v.first → j.count=v.stop-v.first → j.left=pack v.left → j.right=pack v.right →
      8*(program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : DynBrooks.Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : DynBrooks.Config w),c.pc=pc → At P pc (program.emit.code pc) → Matches s (view c) →
        let xs:=ClippedAnchor.centers part ops.length alpha reach
        ∃ k n,k ≤ (program.emit.size+2)*runCost j ops.length reach alpha ∧ n ≤ j.cells ∧ let d:=DynBrooks.run P ω c k
          d.pc=pc+program.emit.size ∧ (d.mem 6).toNat=j.top+n ∧ (d.mem 31).toNat=base+xs.length ∧
          (∀i (h:i<xs.length),(d.mem (base+i)).toNat=xs[i]) ∧ d.input=c.input ∧ d.output=c.output ∧
          (∀i,Outside 64 i → i∉regs → (i<j.top ∨ j.top+n ≤ i) → (i<base ∨ base+xs.length ≤ i) → d.mem i=c.mem i) ∧
          (∀i<k,¬DynBrooks.IsCompleted P (DynBrooks.run P ω c i)) ∧ ∀i ≤ k,(DynBrooks.run P ω c i).coinPos=c.coinPos ∧ usedCells (DynBrooks.run P ω c i) ≤ usedCells c+i
end DynApproxIdx.Main.NativeFringeEdgeQuery


