-- Prove2me | Definitions.hex_1d.hex_32.Def_DynApproxIdx_Main_NativeApproximatePath
-- name    : DynApproxIdx_Main_NativeApproximatePath
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:54:23.108718+00:00
-- url     : https://prove2.me/theorems/1d32f0b0-45e7-51e6-8657-090a2faf7de1
-- title:
--   Native LCE-driven Hamming and edit paths for a screened text window
-- statement:
--   The linked word-RAM matcher follows one bounded sequence of substitutions, insertions and deletions between arbitrary pattern and text offsets. It advances across every equal run with the actual persistent bounded LCE. At most k+1 such probes are made. The substitution path suffices for Hamming matching. A ternary enumeration of 3^k scripts covers precisely all accepting branches in edit mode, including matches ending at the text-window boundary. The control uses a finite register set, preserves the two input words and all I/O, and consumes no random bits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9: verifying a candidate inside a bounded window, with kangaroo-style longest-common-extension jumps for Hamming and all three edit successors.

import Definitions.hex_ad.hex_c7.Def_DynApproxIdx_Main_NativePersistentLCE
import Definitions.hex_37.hex_d1.Def_DynApproxIdx_Main_ShortWindowMatcher

namespace DynApproxIdx.Main.NativeApproximatePath
open NativeLiteralSliceEqual NativePersistentLCE NativeFragmentSplit RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open ErrataDivergence (lcp)

def paths (edit:Bool) (k:ℕ) := if edit then 3^k else 1
def motion (edit:Bool) (z d n:ℕ):Option (ℕ×ℕ):=
  if d=n then (if edit then some (1,0) else none) else
  if edit then (if z%3<1 then some (1,0) else if z%3<2 then some (0,1) else some (1,1)) else some (1,1)

def path (edit:Bool) (read:ℕ→ℕ→ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Bool
  | k,p,q,m,n,z=>
    let d:=min (min m n) (read p q)
    if d=m then true else match k with
    | 0=>false
    | k+1=>match motion edit z d n with
      | none=>false
      | some (i,j)=>path edit read k (p+(d+i)) (q+(d+j)) (m-(d+i)) (n-(d+j)) (z/3)

def shift (i j:ℕ) := assigns [(19,reg 19+(reg 22+.lit i)),(20,reg 20+(reg 22+.lit j)),
  (62,reg 62-(reg 22+.lit i)),(63,reg 63-(reg 22+.lit j)),(60,reg 60-1),(61,reg 61/3)]
def miss := Cmd.set 6 0
def choices := Cmd.ifLt 0 (reg 31) (.ifLt (reg 61%3) 1 (shift 1 0) (.ifLt (reg 61%3) 2 (shift 0 1) (shift 1 1))) (shift 1 1)
def handle := Cmd.ifLt (reg 22) (reg 62)
  (.ifLt 0 (reg 60) (.ifLt (reg 22) (reg 63) choices (.ifLt 0 (reg 31) (shift 1 0) miss)) miss) (.set 6 1)
def stage := Cmd.set 21 (emin (reg 62) (reg 63))
def step := Cmd.seq stage (.seq NativePersistentLCE.program handle)
def loop := Cmd.whileLt 1 (reg 6) step
def program := Cmd.seq (.set 6 2) loop
def scratch := NativePersistentLCE.scratch ∪ ([6,19,20,21,60,61,62,63]:List ℕ).toFinset
def work (m k:ℕ) (rows:List Round) := (NativePersistentLCE.work m rows+14)*(k+1)+2

structure Anchor (s:NatState) (da db tmp ta tb depth:ℕ) (edit:Bool) : Prop where
  first:s.mem 16=da
  second:s.mem 17=db
  depth:s.mem 18=depth
  temp:s.mem 37=tmp
  topA:s.mem 42=ta
  topB:s.mem 59=tb
  canEdit:s.mem 31=(if edit then 1 else 0)

structure Job (s:NatState) (p q m n k z:ℕ) : Prop where
  left:s.mem 19=p
  right:s.mem 20=q
  pattern:s.mem 62=m
  text:s.mem 63=n
  credit:s.mem 60=k
  script:s.mem 61=z

def reads (a b:List ℕ) (p q:ℕ) := lcp (a.drop p) (b.drop q)
def Enumeration : Prop :=
  ∀ (edit:Bool) (rd:ℕ→ℕ→ℕ×ℕ) (k p q m n:ℕ),0<(ShortWindow.visit edit rd k p q m n).score ↔
    ∃z,z<paths edit k ∧ path edit (fun p q=>(rd p q).1) k p q m n z=true

def Natural : Prop :=
  (∀ (R tmp da db ta tb p q m n k z:ℕ) (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (a b:List ℕ) (rs:List Round) (edit:Bool) (s:NatState),
    128≤tmp → tmp+19<R → da<R → db<R → rs.length<R → k<R → z<R → p+m≤a.length → q+n≤b.length →
    Directory R tmp ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs →
    Anchor s da db tmp ta tb rs.length edit → Job s p q m n k z →
    ∃ (i:ℕ) (w:NatState),i≤work m k rs ∧ BEval R program s i w ∧
      w.mem 6=(if path edit (reads a b) k p q m n z then 1 else 0) ∧ w.input=s.input ∧ w.output=s.output ∧
      ∀j,j∉scratch → (j<tmp+10 ∨ tmp+19≤j) → w.mem j=s.mem j) ∧ program.room

def Physical : Prop :=
  ∀ (σ bits tmp da db ta tb p q m n k z:ℕ) (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (a b:List ℕ) (rs:List Round) (edit:Bool) (s:NatState),
    128≤tmp → tmp+19<cap σ → da<cap σ → db<cap σ → rs.length<cap σ → k<cap σ → z<cap σ → p+m≤a.length → q+n≤b.length →
    Directory (cap σ) tmp ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs →
    Anchor s da db tmp ta tb rs.length edit → Job s p q m n k z → (8*(program.degree+1))*Nat.clog 2 (σ+3)≤bits →
    ∀ (P:DynBrooks.Program) (η:ℕ→BitVec bits) (pc:ℕ) (c:DynBrooks.Config bits),c.pc=pc → At P pc (program.emit.code pc) → Matches s (view c) →
    ∃ t,t≤(program.emit.size+2)*work m k rs ∧ let d:=DynBrooks.run P η c t
      d.pc=pc+program.emit.size ∧ (d.mem 6).toNat=(if path edit (reads a b) k p q m n z then 1 else 0) ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀j,Outside 64 j → j∉scratch → (j<tmp+10 ∨ tmp+19≤j) → d.mem j=c.mem j) ∧
      (∀j<t,¬DynBrooks.IsCompleted P (DynBrooks.run P η c j)) ∧ ∀j≤t,(DynBrooks.run P η c j).coinPos=c.coinPos ∧ usedCells (DynBrooks.run P η c j)≤usedCells c+j

end DynApproxIdx.Main.NativeApproximatePath


