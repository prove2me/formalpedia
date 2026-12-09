-- Prove2me | Definitions.hex_e8.hex_fd.Def_DynApproxIdx_Main_NativeLiteralSliceEqual
-- name    : DynApproxIdx_Main_NativeLiteralSliceEqual
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:39:01.582047+00:00
-- url     : https://prove2.me/theorems/e8fdd8e9-c0c8-5230-9ba1-f8a9beeb1691
-- title:
--   Fixed native slice-comparison program over paired persistent parse directories
-- statement:
--   The linked word-RAM program compares arbitrary bounded slices of two words stored in a common persistent recompression grammar. It walks the two five-word pass directories in lockstep, compares the intrinsic left and right boundary symbols and arities, then checks the terminal tag. It returns one exactly when the literal slices are equal. The instruction bound is a fixed constant times the sum of the two source-tree heights plus one per pass. The program uses a reusable nine-word tree scratch record and fixed workspace registers, preserves both stored parses and all input/output, and consumes no random bits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 4–5 and 9: comparing literal fragments without expanding them and the LCE queries on bounded search windows. The persistent indexing layout and native traversal are part of the word-RAM implementation.

import Definitions.hex_ec.hex_67.Def_DynApproxIdx_Main_NativeFragmentSplit
import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout

namespace DynApproxIdx.Main.NativeLiteralSliceEqual
open NativeFragmentSplit NativeFragmentEndpoint NativeParseInfo NativeContextRead NativeNumericFormation SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open FixedScaleController (PassRow rowAt)

/-- An entry in a pair of existing persistent parse directories. Both operands
were built with the same partition on this pass; each may use its own memory
plane, tree encoding and root pointer. -/
structure Side where
  row : PassRow
  tree : Option Bin
  decode : ℕ→ParseSymbol
structure Round where
  op : FragmentPass
  a : Side
  b : Side

def half : FragmentPass→Bool | .runs=>false | .half _=>true
def Names (R : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (xs:List ParseSymbol) :=
  ∀ x∈xs,name x+1<R ∧ inv (name x)=x
structure RowSource (R q d : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (op:FragmentPass) (xs:List ParseSymbol) (a:Side) (m:ℕ→ℕ) : Prop where
  low : 128≤d
  endRow : d+5≤q
  entry : rowAt m d 0 a.row
  rootFit : a.row.source<R
  planeFit : a.row.companion<R
  population : a.row.population=xs.length
  mode : a.row.half=half op
  content : words a.decode a.tree=xs
  tree : Frontier R a.row.companion q op a.decode name m a.row.source a.tree
  names : Names R name inv xs

def topTag (name:ParseSymbol→ℕ) (xs:List ParseSymbol) := (xs.head?.map (fun v=>name v+1)).getD 0
structure Terminal (R q tag:ℕ) (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (xs:List ParseSymbol) (m:ℕ→ℕ) : Prop where
  low : 128≤tag
  high : tag<q
  single : xs.length≤1
  stored : m tag=topTag name xs
  names : Names R name inv xs

def Directory (R q ta tb :ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (m:ℕ→ℕ) :
    ℕ→ℕ→List ParseSymbol→List ParseSymbol→List Round→Prop
  | _,_,xs,ys,[]=>Terminal R q ta name inv xs m ∧ Terminal R q tb name inv ys m
  | da,db,xs,ys,r::rs=>RowSource R q da name inv r.op xs r.a m ∧ RowSource R q db name inv r.op ys r.b m ∧
    Directory R q ta tb name inv m (da+5) (db+5) (r.op.apply xs) (r.op.apply ys) rs

def pick (d l h:ℕ) := assigns [(44,cell d 0),(46,cell d 1),(36,cell d 4),(45,reg l),(50,reg h)]
def read (d l h:ℕ) := Cmd.seq (pick d l h) (.ifLt 0 (cell d 2)
  (NativeFragmentSplit.program .pairs) (NativeFragmentSplit.program .runs))
def stash := assigns [(0,reg 52),(1,reg 51),(2,reg 56),(3,reg 55),(32,reg 57),(33,reg 58)]
def eqBit (a b:Expr) := (1:Expr)-((a-b)+(b-a))
def gate := reg 30*eqBit (reg 0) (reg 52)*eqBit (reg 1) (reg 51)*eqBit (reg 2) (reg 56)*eqBit (reg 3) (reg 55)
def advance := assigns [(30,gate),(34,reg 57),(35,reg 58),(27,reg 27+5),(28,reg 28+5),(29,reg 29-1)]
def step := Cmd.seq (read 27 32 33) (.seq stash (.seq (read 28 34 35) advance))
def loop := Cmd.whileLt 0 (reg 29) step
def terminal (l h addr dst:ℕ) := Cmd.ifLt (reg l) (reg h) (.set dst (.load (reg addr))) (.set dst 0)
def finish := Cmd.seq (terminal 32 33 42 0) (.seq (terminal 34 35 59 1) (.set 30 (reg 30*eqBit (reg 0) (reg 1))))
def program := Cmd.seq (.set 30 1) (.seq loop finish)

def rowCells := NativeFragmentSplit.scratch ∪ ([36,44,46,50]:List ℕ).toFinset
def scratch := rowCells ∪ ([0,1,2,3,27,28,29,30,32,33,34,35]:List ℕ).toFinset
def work : List Round→ℕ
  | []=>12
  | r::rs=>192*(depth r.a.tree+1)+192*(depth r.b.tree+1)+150+work rs

structure Cursor (s:NatState) (da db q ta tb n l r u v:ℕ) : Prop where
  first : s.mem 27=da
  second : s.mem 28=db
  remaining : s.mem 29=n
  temp : s.mem 37=q
  topA : s.mem 42=ta
  topB : s.mem 59=tb
  leftA : s.mem 32=l
  rightA : s.mem 33=r
  leftB : s.mem 34=u
  rightB : s.mem 35=v

def Natural : Prop :=
  (∀ (R q da db ta tb l r u v:ℕ) (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol)
      (a b:List ℕ) (rs:List Round) (s:NatState),128≤q → q+19<R → rs.length<R → l≤r → r≤a.length → u≤v → v≤b.length →
    Directory R q ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs →
    Cursor s da db q ta tb rs.length l r u v →
    ∃ (n:ℕ) (d:NatState), n≤work rs ∧ BEval R program s n d ∧
      d.mem 30=(if (a.drop l).take (r-l)=(b.drop u).take (v-u) then 1 else 0) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀j,j∉scratch → (j<q+10 ∨ q+19≤j) → d.mem j=s.mem j) ∧ program.room

def Physical : Prop :=
  ∀ (σ w q da db ta tb l r u v:ℕ) (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (a b:List ℕ) (rs:List Round) (s:NatState),
    128≤q → q+19<cap σ → rs.length<cap σ → l≤r → r≤a.length → u≤v → v≤b.length →
    Directory (cap σ) q ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs →
    Cursor s da db q ta tb rs.length l r u v → (8*(program.degree+1))*Nat.clog 2 (σ+3) ≤ w →
    ∀ (P:DynBrooks.Program) (η:ℕ→BitVec w) (pc:ℕ) (c:DynBrooks.Config w),c.pc=pc → At P pc (program.emit.code pc) → Matches s (view c) →
    ∃ n,n≤(program.emit.size+2)*work rs ∧ let d:=DynBrooks.run P η c n
      d.pc=pc+program.emit.size ∧ (d.mem 30).toNat=(if (a.drop l).take (r-l)=(b.drop u).take (v-u) then 1 else 0) ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀j,Outside 64 j → j∉scratch → (j<q+10 ∨ q+19≤j) → d.mem j=c.mem j) ∧
      (∀b<n,¬DynBrooks.IsCompleted P (DynBrooks.run P η c b)) ∧ ∀b≤n,(DynBrooks.run P η c b).coinPos=c.coinPos ∧ usedCells (DynBrooks.run P η c b)≤usedCells c+b

end DynApproxIdx.Main.NativeLiteralSliceEqual


