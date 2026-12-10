-- Prove2me | Definitions.hex_03.hex_36.Def_DynApproxIdx_Main_NativeAnchorEdgeBands
-- name    : DynApproxIdx_Main_NativeAnchorEdgeBands
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T10:34:25.227948+00:00
-- url     : https://prove2.me/theorems/0336d574-47c1-55f5-b3cf-f0730d5911f4
-- title:
--   Bounded edge-band iteration and physical coordinate output
-- statement:
--   For a substring represented by its balanced run-row tree, the word RAM returns exactly the clipped anchor coordinates, in order. With parse depth d, context reach r, and child radius a, it emits at most 4(d+r+1)(a+1) words. Its time is bounded by a constant times (d+r+1)(h+a+1), where h is the tree height. The output is appended to a supplied buffer and the tree is preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, boundary anchor positions of a clipped signature parse.

import Definitions.hex_25.hex_8a.Def_DynApproxIdx_Main_MeasuredAnchorArena
import Definitions.hex_ed.hex_94.Def_DynApproxIdx_Main_SubstringAnchorIndex
namespace DynApproxIdx.Main.NativeAnchorEdgeBands
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
def front (n r : ℕ) := min n (r+1)
def back (n r : ℕ) := min (n-front n r) (r+1)
def size (n r : ℕ) := front n r+back n r
def rank (n r i : ℕ) := if i<front n r then i else n-back n r+(i-front n r)
def frontE (n r : Expr) := Expr.bin .min n (r+1)
def backE (n r : Expr) := Expr.bin .min (n-frontE n r) (r+1)
def rankE (n r i : Expr) := n-backE n r+(i-frontE n r)
def route (n r : Expr) (counter dst : ℕ) := Cmd.ifLt (reg counter) (frontE n r) (.set dst (reg counter))
  (.set dst (rankE n r (reg counter)))
def visit (n r : Expr) (counter dst : ℕ) (f : Cmd) := Cmd.seq (route n r counter dst) (.seq f (.set counter (reg counter+1)))
def loop (n r : Expr) (counter dst : ℕ) (f : Cmd) := Cmd.whileLt (reg counter) (frontE n r+backE n r) (visit n r counter dst f)
def scan (n r : Expr) (counter dst : ℕ) (f : Cmd) := Cmd.seq (.set counter 0) (loop n r counter dst f)
def V (R : ℕ) (s : NatState) (x : Expr) (v : ℕ) := x.small R s.mem ∧ x.eval s.mem=v
structure Driver (R n r counter dst baseCost : ℕ) (ne re : Expr) (code : Cmd) (I : List ℕ→NatState→Prop) : Prop where
  counterSmall : counter<64
  distinct : counter≠dst
  numbers : n<R ∧ r<R ∧ 1<R
  operands : ∀xs s,I xs s → V R s ne n ∧ V R s re r
  admin : ∀xs s j v,I xs s → j=counter ∨ j=dst → I xs (s.put j v)
  run : ∀i s,i<size n r → I ((AnchorCatalog.offsets n r).take i) s → s.mem counter=i → s.mem dst=rank n r i →
    ∃ k d,k ≤ baseCost ∧ BEval R code s k d ∧ d.mem counter=i ∧ I ((AnchorCatalog.offsets n r).take (i+1)) d
def Spec : Prop := ∀ (R n r i j b : ℕ) (ne re : Expr) (code : Cmd) (I : List ℕ→NatState→Prop),
  Driver R n r i j b ne re code I → ∀s,I [] s →
    ∃ k d,k ≤ 2+size n r*(b+4) ∧ BEval R (scan ne re i j code) s k d ∧ d.mem i=size n r ∧ I (AnchorCatalog.offsets n r) d
end DynApproxIdx.Main.NativeAnchorEdgeBands
namespace DynApproxIdx.Main.NativeAnchorEdgeBands
open RangeTree.RAM MeasuredAnchorRAMLookup
open RangeTree.RAM.Expr (reg)
def appendCmd := Cmd.seq (.store (reg 31) (reg 24+(reg 27+1)*reg 25)) (.set 31 (reg 31+1))
def readRow := cmds [.set 50 (reg 32),.set 51 (reg 29),MeasuredAnchorRAMLookup.program .rows .letters,
  .set 24 (reg 52),.set 25 (field 5),.set 26 (field 4)]
def processRow := Cmd.seq readRow (scan (reg 26) (reg 33) 28 27 appendCmd)
def collect := scan (reg 35) (reg 34) 30 29 processRow
def rowCells (x : IndexedAnchorRows.Reading) (rad : ℕ) := (AnchorCatalog.offsets x.2.1 rad).map (fun d=>x.1+(d+1)*x.2.2)
def out (data : IndexedAnchorRows.RowSeq) (d r a : ℕ) := (IndexedAnchorRows.select data d a r).1
def capacity (d r a : ℕ) := (2*(d+r+1))*(2*(a+1))
def cost (d r a h : ℕ) := 2+2*(d+r+1)*(5*h+13+12*(a+1))
def outerRegs : Finset ℕ := {24,25,26,27,28,29,30,50,51,52}
def innerRegs : Finset ℕ := {27,28}
/-- The write pointer follows the appended prefix. Every other permanent cell is preserved. -/
structure Emits (regs : Finset ℕ) (base : ℕ) (s : NatState) (xs : List ℕ) (t : NatState) : Prop where
  ptr : t.mem 31=base+xs.length
  words : ∀ i (h:i<xs.length),t.mem (base+i)=xs[i]
  frame : ∀j,j∉regs → j≠31 → (j<base ∨ base+xs.length ≤ j) → t.mem j=s.mem j
  inp : t.input=s.input
  output : t.output=s.output

def RowHeap (R base root : ℕ) (s : NatState) (tree : IndexedAnchorRows.RowSeq) :=
  ∀ t,tree=some t → MeasuredAnchorArena.placed R base s.mem root (encode rowPayload t)
def TreeSpec : Prop := ∀ (R base root d r a : ℕ) (tree : IndexedAnchorRows.RowSeq) (s : NatState),
  128 ≤ base → base+capacity d r a<R → root<R → d+r<R → a<R → IndexedAnchorRows.counted tree<R →
  s.mem 31=base → s.mem 32=root → s.mem 33=a → s.mem 34=d+r → s.mem 35=IndexedAnchorRows.counted tree →
  MeasuredSequence.Sound IndexedAnchorRows.operations tree → RowHeap R base root s tree →
  ∃ k t,k ≤ cost d r a (2*IndexedAnchorRows.height tree) ∧ BEval R collect s k t ∧
    Emits outerRegs base s (out tree d r a) t
def ClippedSpec : Prop := ∀ (word : List ParseSymbol) (tree : IndexedAnchorRows.RowSeq) (d r a : ℕ),
  MeasuredSequence.Sound IndexedAnchorRows.operations tree → MeasuredSequence.flatten tree=(parseRuns word).map IndexedAnchorRows.packed →
  out tree d r a=ClippedAnchor.centers word d a r ∧ (out tree d r a).length ≤ capacity d r a
def LinkedSpec : Prop := ∀ (σ w base root d r a : ℕ) (tree : IndexedAnchorRows.RowSeq) (word : List ParseSymbol) (s : NatState),
  let R:=cap σ
  128 ≤ base → base+capacity d r a<R → root<R → d+r<R → a<R → IndexedAnchorRows.counted tree<R →
  s.mem 31=base → s.mem 32=root → s.mem 33=a → s.mem 34=d+r → s.mem 35=IndexedAnchorRows.counted tree →
  MeasuredSequence.Sound IndexedAnchorRows.operations tree → RowHeap R base root s tree →
  MeasuredSequence.flatten tree=(parseRuns word).map IndexedAnchorRows.packed →
  8*(collect.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  ∀ (P : DynBrooks.Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : DynBrooks.Config w),c.pc=pc → At P pc (collect.emit.code pc) → Matches s (view c) →
    let xs:=ClippedAnchor.centers word d a r
    ∃ k,k ≤ (collect.emit.size+2)*cost d r a (2*IndexedAnchorRows.height tree) ∧ let last:=DynBrooks.run P ω c k
      last.pc=pc+collect.emit.size ∧ (last.mem 31).toNat=base+xs.length ∧ (∀j (h:j<xs.length),(last.mem (base+j)).toNat=xs[j]) ∧
      last.input=c.input ∧ last.output=c.output ∧ (∀j,Outside 64 j → j∉outerRegs → j≠31 → (j<base ∨ base+xs.length ≤ j) → last.mem j=c.mem j) ∧
      (∀i<k,¬DynBrooks.IsCompleted P (DynBrooks.run P ω c i)) ∧ ∀i ≤ k,(DynBrooks.run P ω c i).coinPos=c.coinPos ∧ usedCells (DynBrooks.run P ω c i) ≤ usedCells c+i
end DynApproxIdx.Main.NativeAnchorEdgeBands


