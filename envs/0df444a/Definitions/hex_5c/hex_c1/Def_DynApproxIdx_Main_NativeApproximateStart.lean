-- Prove2me | Definitions.hex_5c.hex_c1.Def_DynApproxIdx_Main_NativeApproximateStart
-- name    : DynApproxIdx_Main_NativeApproximateStart
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T22:01:53.812604+00:00
-- url     : https://prove2.me/theorems/5cc17943-63c6-5239-aba4-c4102dc5eef1
-- title:
--   Enumerate all bounded edit scripts at one candidate start in native code
-- statement:
--   The linked machine decides whether any legal Hamming or edit path succeeds from a given pair of starting offsets and bounded remaining lengths. It calculates the script population itself, restarts the persistent LCE path machine for every script, and returns a single Boolean even if many edit scripts certify the same text occurrence. Eight private words hold the common restart data, ordinal, population, and accumulated result. All input, output, parse directories, and unrelated memory are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9: verify the admissible starts of a bounded window using LCE-backed approximate matching. The ternary loop is a concrete implementation of the three bounded edit successors.

import Definitions.hex_1d.hex_32.Def_DynApproxIdx_Main_NativeApproximatePath

namespace DynApproxIdx.Main.NativeApproximateStart
open NativeLiteralSliceEqual NativePersistentLCE NativeApproximatePath NativeFragmentSplit NativeParseInfo SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def addr (i:ℕ) := reg 37+.lit i
def get (i:ℕ) := Expr.load (addr i)
def put (i:ℕ) (v:Expr) := Cmd.store (addr i) v
def stores : List (ℕ×Expr) → Cmd
  | []=>.skip
  | (r,v)::xs=>.seq (put r v) (stores xs)

def save := stores [(20,reg 19),(21,reg 20),(22,reg 62),(23,reg 63),(24,reg 60)]
def powerLoop := Cmd.whileLt 0 (reg 61) (assigns [(6,reg 6*3),(61,reg 61-1)])
def power := Cmd.seq (assigns [(6,1),(61,reg 60)]) (.ifLt 0 (reg 31) powerLoop .skip)
def reset := stores [(25,0),(26,reg 6),(27,0)]
def restore := assigns [(19,get 20),(20,get 21),(62,get 22),(63,get 23),(60,get 24),(61,get 25)]
def record := stores [(27,emin 1 (get 27+reg 6)),(25,get 25+1)]
def step := Cmd.seq restore (.seq NativeApproximatePath.program record)
def loop := Cmd.whileLt (get 25) (get 26) step
def program := Cmd.seq save (.seq power (.seq reset (.seq loop (.set 6 (get 27)))))
def work (m k:ℕ) (r:List Round) (edit:Bool):=(NativeApproximatePath.work m k r+10)*paths edit k+3*k+16

/-- Each script begins at the same two offsets and sees the same text window
and edit budget. The stop field is a single success bit, even when several edit
scripts witness the same occurrence. Immutable rows lie below the scratch base;
only the eight restart fields 20–27 and query scratch below them are used. -/
def Natural : Prop :=
  (∀ (R tmp da db ta tb p q m n k z:ℕ) (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (a b:List ℕ) (rs:List Round) (edit:Bool) (s:NatState),
    128≤tmp → tmp+28<R → da<R → db<R → rs.length<R → k<R → paths edit k<R → p+m≤a.length → q+n≤b.length →
    Directory R tmp ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs →
    Anchor s da db tmp ta tb rs.length edit → Job s p q m n k z →
    ∃ (i:ℕ) (w:NatState),i≤work m k rs edit ∧ BEval R program s i w ∧
      w.mem 6=(if 0<(ShortWindow.visit edit (fun p q=>(reads a b p q,0)) k p q m n).score then 1 else 0) ∧
      w.input=s.input ∧ w.output=s.output ∧
      ∀j,j∉NativeApproximatePath.scratch → (j<tmp+10 ∨ tmp+28≤j) → w.mem j=s.mem j) ∧ program.room

def Physical : Prop :=
  ∀ (σ bits tmp da db ta tb p q m n k z:ℕ) (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (a b:List ℕ) (rs:List Round) (edit:Bool) (s:NatState),
    128≤tmp → tmp+28<cap σ → da<cap σ → db<cap σ → rs.length<cap σ → k<cap σ → paths edit k<cap σ → p+m≤a.length → q+n≤b.length →
    Directory (cap σ) tmp ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs →
    Anchor s da db tmp ta tb rs.length edit → Job s p q m n k z → (8*(program.degree+1))*Nat.clog 2 (σ+3)≤bits →
    ∀ (P:DynBrooks.Program) (η:ℕ→BitVec bits) (pc:ℕ) (c:DynBrooks.Config bits),c.pc=pc → At P pc (program.emit.code pc) → Matches s (view c) →
    ∃ t,t≤(program.emit.size+2)*work m k rs edit ∧ let d:=DynBrooks.run P η c t
      d.pc=pc+program.emit.size ∧ (d.mem 6).toNat=(if 0<(ShortWindow.visit edit (fun p q=>(reads a b p q,0)) k p q m n).score then 1 else 0) ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀j,Outside 64 j → j∉NativeApproximatePath.scratch → (j<tmp+10 ∨ tmp+28≤j) → d.mem j=c.mem j) ∧
      (∀j<t,¬DynBrooks.IsCompleted P (DynBrooks.run P η c j)) ∧ ∀j≤t,(DynBrooks.run P η c j).coinPos=c.coinPos ∧ usedCells (DynBrooks.run P η c j)≤usedCells c+j

end DynApproxIdx.Main.NativeApproximateStart


