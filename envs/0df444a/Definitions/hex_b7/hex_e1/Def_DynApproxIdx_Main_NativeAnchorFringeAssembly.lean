-- Prove2me | Definitions.hex_b7.hex_e1.Def_DynApproxIdx_Main_NativeAnchorFringeAssembly
-- name    : DynApproxIdx_Main_NativeAnchorFringeAssembly
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T13:46:09.265498+00:00
-- url     : https://prove2.me/theorems/b7e13e3e-7559-5211-983b-51e159aaf07f
-- title:
--   Measured run-tree construction from a shared substring and two fringe buffers
-- statement:
--   Given the global measured run tree and the two bounded fringe buffers of the substring view, the machine returns a persistent tree for the clipped substring. Its row payloads agree exactly with run compression of the clipped layer, including the original-letter widths. The assembly costs O(h+d+1) time and new words for global tree height h and parse depth d, and preserves earlier records.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, the two-fringe substring view used for interval occurrence tests.

import Definitions.hex_4c.hex_b3.Def_DynApproxIdx_Main_NativeAnchorRowSplit
namespace DynApproxIdx.Main.NativeAnchorFringeAssembly
open RangeTree.RAM MeasuredAnchorRAMLookup MeasuredAnchorArena NativeAnchorRowSplit
open RangeTree.RAM.Expr (reg)
abbrev Row := IndexedAnchorRows.NumericRow
def payload (r : Row) := rowPayload r
def table (base : ℕ) (rows : List Row) (m : ℕ→ℕ) := ∀i (h:i<rows.length),
  m (base+2*i)=rows[i].1 ∧ m (base+2*i+1)=rows[i].2
def mass (axis : Axis) (rs : List Row) := total axis (rs.map payload)
def addRow (rev : Bool) (a : Part) (r : Row) := if rev then join (some (.leaf (payload r))) a else join a (some (.leaf (payload r)))
def build (rev : Bool) (a : Part) (xs : List Row) := xs.foldl (addRow rev) a
def index (rev : Bool) : Expr := if rev then reg 47-(reg 48+1) else reg 48
def entry (rev : Bool) := reg 46+2*index rev
def readPayload (rev : Bool) := cmds [.set 9 (.load (entry rev)),.set 10 (.load (entry rev+1)),.set 7 (reg 9*reg 10),.set 8 1]
def fresh := cmds [leafCmd,.set 50 (reg 6),.set 6 (reg 6+9)]
def body (rev : Bool) := cmds [readPayload rev,fresh,merge rev (reg 50),.set 48 (reg 48+1)]
def walk (rev : Bool) := Cmd.whileLt (reg 48) (reg 47) (body rev)
def attach (rev : Bool) := Cmd.seq (.set 48 0) (walk rev)
def touched (rev : Bool) : Finset ℕ := {6,7,8,9,10,48,50,acc rev}
def Actual (R top base : ℕ) (rev : Bool) (a : Part) (rows : List Row) (s : NatState) : Prop :=
  128 ≤ base ∧ base+2*rows.length ≤ top ∧ table base rows s.mem ∧
  s.mem 46=base ∧ s.mem 47=rows.length ∧ s.mem 6=top ∧ placedPart R top s.mem (s.mem (acc rev)) a
def Spec : Prop := ∀ (R top base : ℕ) (rev : Bool) (a : Part) (rows : List Row) (s : NatState),
  Actual R top base rev a rows s → top+18*rows.length+10<R →
  (∀x∈rows,x.1<R ∧ x.2<R) → (∀axis,tally axis a+mass axis rows<R) →
  let z:=build rev a (if rev then rows.reverse else rows)
  ∃ k n d,k ≤ 2+32*rows.length ∧ n ≤ 18*rows.length ∧ BEval R (attach rev) s k d ∧
    d.mem 6=top+n ∧ placedPart R (top+n) d.mem (d.mem (acc rev)) z ∧ d.input=s.input ∧ d.output=s.output ∧
    ∀j,j∉touched rev → (j<top ∨ top+n ≤ j) → d.mem j=s.mem j
def sideArgs (rev : Bool) := cmds [.set (acc rev) (reg (acc (!rev))),.set 46 (reg (if rev then 38 else 40)),.set 47 (reg (if rev then 39 else 41))]
def sideCmd (rev : Bool) := Cmd.seq (sideArgs rev) (attach rev)
def program := cmds [sectionCmd,sideCmd true,sideCmd false]
def materialize (t : Part) (lo len : ℕ) (left right : List Row) :=
  build false (build true (sectionTree lo len t) left.reverse) right
def regs : Finset ℕ := NativeAnchorRowSplit.regs ∪ touched true ∪ touched false ∪ {46,47}
structure Job where
  globalTree : Part
  root : ℕ
  top : ℕ
  lo : ℕ
  count : ℕ
  lb : ℕ
  rb : ℕ
  left : List Row
  right : List Row
def Job.cells (j : Job) := sectionWords j.globalTree+18*(j.left.length+j.right.length)
def Job.ticks (j : Job) := sectionTime j.globalTree+10+32*(j.left.length+j.right.length)
def Job.tree (j : Job) := materialize j.globalTree j.lo j.count j.left j.right
structure Ready (R : ℕ) (j : Job) (s : NatState) : Prop where
  leftArea : 128 ≤ j.lb ∧ j.lb+2*j.left.length ≤ j.top
  rightArea : 128 ≤ j.rb ∧ j.rb+2*j.right.length ≤ j.top
  space : j.top+j.cells+10<R
  first : j.lo<R
  length : j.count<R
  sizes : ∀r∈j.left++j.right,r.1<R ∧ r.2<R
  measures : ∀ax,tally ax (sectionTree j.lo j.count j.globalTree)+mass ax j.left+mass ax j.right<R
  heap : placedPart R j.top s.mem j.root j.globalTree
  parameters : s.mem 6=j.top ∧ s.mem 50=j.root ∧ s.mem 51=j.lo ∧ s.mem 55=j.count ∧
    s.mem 38=j.lb ∧ s.mem 39=j.left.length ∧ s.mem 40=j.rb ∧ s.mem 41=j.right.length
  leftTable : table j.lb j.left s.mem
  rightTable : table j.rb j.right s.mem
def AssemblySpec : Prop := ∀ R (j : Job) s,Ready R j s →
  ∃ k n d,k ≤ j.ticks ∧ n ≤ j.cells ∧ BEval R program s k d ∧ d.mem 6=j.top+n ∧
    placedPart R (j.top+n) d.mem (d.mem 53) j.tree ∧ d.input=s.input ∧ d.output=s.output ∧
    ∀i,i∉regs → (i<j.top ∨ j.top+n ≤ i) → d.mem i=s.mem i
def pack (xs : List ParseRunRow) := xs.map IndexedAnchorRows.packed
def SliceSpec : Prop := ∀ (w : List ParseSymbol) (ops : List FragmentPass) (l r : ℕ),l ≤ r → r ≤ w.length →
  let top:=IndexedFragmentKeys.topLayer w ops
  let view:=SubstringFringeView.rowView (IndexedFragmentKeys.makeRow .runs top) (SubstringFringeView.sliceView w ops l r).1
  let part:=IndexedFragmentKeys.topLayer (layerSlice w l r) ops
  ∀ (j : Job),flat j.globalTree=(pack (parseRuns top)).map payload → j.lo=view.first → j.count=view.stop-view.first →
    j.left=pack view.left → j.right=pack view.right →
    flat j.tree=(pack (parseRuns part)).map payload ∧ depth j.tree ≤ 4*depth j.globalTree+3+2*(ops.length+1) ∧
    j.left.length+j.right.length ≤ 2*(ops.length+1)
def LinkedSpec : Prop := ∀ (σ w : ℕ) (j : Job) (s : NatState),Ready (cap σ) j s → 8*(program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  ∀ (P : DynBrooks.Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : DynBrooks.Config w),c.pc=pc → At P pc (program.emit.code pc) → Matches s (view c) →
    ∃ k n,k ≤ (program.emit.size+2)*j.ticks ∧ n ≤ j.cells ∧ let d:=DynBrooks.run P ω c k
      d.pc=pc+program.emit.size ∧ (d.mem 6).toNat=j.top+n ∧
      placedPart (cap σ) (j.top+n) (fun i=>(d.mem i).toNat) (d.mem 53).toNat j.tree ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀i,Outside 64 i → i∉regs → (i<j.top ∨ j.top+n ≤ i) → d.mem i=c.mem i) ∧
      (∀i<k,¬DynBrooks.IsCompleted P (DynBrooks.run P ω c i)) ∧ ∀i ≤ k,(DynBrooks.run P ω c i).coinPos=c.coinPos ∧ usedCells (DynBrooks.run P ω c i) ≤ usedCells c+i
end DynApproxIdx.Main.NativeAnchorFringeAssembly


