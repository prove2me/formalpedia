-- Prove2me | Definitions.hex_ee.hex_d0.Def_DynApproxIdx_Main_NativeMeasuredSplice
-- name    : DynApproxIdx_Main_NativeMeasuredSplice
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:24:31.936262+00:00
-- url     : https://prove2.me/theorems/eed0036b-655a-522f-a186-d05fe9ceead3
-- title:
--   Persistent native measured sequence splice for editable parse rows
-- statement:
--   One word-RAM call splices a balanced sequence of canonical parse rows, repairs its two companion layouts, and returns a root supporting ordinal, raw-coordinate, and compression-endpoint reads. The allowed repair interval may also contain an unmeasured replacement constructed immediately before the splice.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_df.hex_2a.Def_DynApproxIdx_Main_NativeCompanionReplay
import Definitions.hex_89.hex_dd.Def_DynApproxIdx_Main_NativeSpliceProvenance

namespace DynApproxIdx.Main.NativeMeasuredSplice
open RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence MeasuredSpliceCompanion MeasuredCompanionSweep
open NativeCompanionReplay NativeCompanionSchedule
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (Pass)

structure Arena where
  R : ℕ
  B : ℕ
  limit : ℕ
  C : ℕ
  jobs : ℕ
  heightBound : ℕ

def Enough (a : Arena) := a.B<a.R ∧ 128 ≤ a.limit ∧ a.limit ≤ a.C ∧ base a.C a.limit+32 ≤ a.jobs ∧
  a.jobs+a.limit+1<a.R ∧ a.heightBound+1<a.R

def atRecord (mode : Pass) (C : ℕ) (m : ℕ→ℕ) (p : ℕ) (t : Bin) :=
  record m (viewPtr C p) (viewPtr C (m (p+5))) (viewPtr C (m (p+6))) (weighted t) ∧
  NativeParseInfo.stored m (base C p) (summary mode t)

/-- Persistent roots from this pass use the same coordinate and endpoint plane.
The demand bits for all still-unallocated source addresses are zero. -/
def Healthy (mode : Pass) (a : Arena) (top : ℕ) (m : ℕ→ℕ) (done : Finset ℕ) :=
  (∀p∈done,∃t,placed a.B a.R top m p t ∧ atRecord mode a.C m p t ∧ children m p done t) ∧
  (∀p,p<a.limit → m (base a.C p)=bit done p) ∧
  (∀p,top ≤ p → p<a.limit → m (base a.C p+19)=0)

def rootReady (m : ℕ→ℕ) (done : Finset ℕ) (r : ℕ) : Table→Prop
  | none=>True
  | some _=>m r∈done

def frontier (s : NatState) (r lo : ℕ) (done : Finset ℕ) (t : Table) :=
  ∀p∈SignatureProvenance.optional s r t,p<lo → p∈done

def rawMass (l : List Entry) := (l.map (fun x=>(decode x.1).1*(decode x.1).2)).sum

def rowInputs (x y : Table) := ∀e∈flatten x++flatten y,labelAllowed e.1

def moves : List (ℕ×ℕ) := [(20,57),(21,56),(22,6),(35,54),(36,58),(38,59),(39,59)]
def moveAll : List (ℕ×ℕ)→Cmd
  | []=>.skip
  | (r,i)::rest=>.seq (.set r (reg i)) (moveAll rest)
def program (mode : Pass) := Cmd.seq (.set 56 (reg 60)) (.seq nativeSplice
  (.ifLt 0 (reg 54) (.seq (moveAll moves) (NativeCompanionReplay.program mode)) .skip))

def registers : Finset ℕ := spliceRegisters ∪ {7,8,9,10,11,12,13,14,15,20,21,22,23,24,25,26,35,36,37,38,39,40,56}
def touched (a : Arena) (lo hi i : ℕ) := i∈registers ∨ (lo ≤ i ∧ i<hi) ∨
  (base a.C lo ≤ i ∧ i<base a.C hi) ∨ (a.jobs ≤ i ∧ i<a.jobs+(hi-lo))
def time (a : Arena) (x y : Table) (i n pending : ℕ) := let W:=pending+spliceWords x y i n
  spliceTicks x y i n+(2*a.heightBound+1)*(11*W+4)+48*W+18

def lookupReady (mode : Pass) (a : Arena) (m : ℕ→ℕ) (r : ℕ) : Table→Prop
  | none=>m r=0
  | some t=>MeasuredAnchorRAMLookup.stored a.R m (viewPtr a.C (m r)) (weighted (SignatureArena.encode t)) ∧
    NativeParseInfo.stored m (base a.C (m r)) (summary mode (SignatureArena.encode t))

/-- The scan may start before either the short replacement construction
or the splice. All old operand pointers on that frontier have been repaired. -/
structure Input (mode : Pass) (a : Arena) (lo top : ℕ) (x y : Table) (i n : ℕ) (old : Finset ℕ) (s : NatState) : Prop where
  arena : Enough a
  start : 128 ≤ lo
  pending : lo ≤ top
  capacity : top+spliceWords x y i n ≤ a.limit
  count : optCount x+optCount y<a.R
  cut : i<a.R
  remove : n<a.R
  text : rawMass (flatten x)+rawMass (flatten y)<a.R
  height : 2*Nat.log 2 (optCount x+optCount y+1) ≤ a.heightBound
  rows : rowInputs x y
  oldTree : Sound orderOps x
  newTree : Sound orderOps y
  reg6 : s.mem 6=top
  reg52 : s.mem 52=i
  reg53 : s.mem 53=n
  reg57 : s.mem 57=a.C
  reg58 : s.mem 58=a.heightBound
  reg59 : s.mem 59=a.jobs
  reg60 : s.mem 60=lo
  left : optionPlaced a.B a.R top s 50 x
  right : optionPlaced a.B a.R top s 51 y
  prepared : Healthy mode a lo s.mem old
  leftFrontier : frontier s 50 lo old x
  rightFrontier : frontier s 51 lo old y

def Result (mode : Pass) (a : Arena) (top words : ℕ) (output : Table) (done : Finset ℕ) (s : NatState) :=
  s.mem 6=top+words ∧ optionPlaced a.B a.R (top+words) s 54 output ∧ rootReady s.mem done 54 output ∧
  Healthy mode a (top+words) s.mem done ∧ lookupReady mode a s.mem 54 output

end DynApproxIdx.Main.NativeMeasuredSplice


