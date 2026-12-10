-- Prove2me | Definitions.hex_1c.hex_5a.Def_DynApproxIdx_Main_NativeIntervalTraversal
-- name    : DynApproxIdx_Main_NativeIntervalTraversal
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T10:14:26.81782+00:00
-- url     : https://prove2.me/theorems/1c5aeb6d-81f4-57f7-9551-b0964ee2acd8
-- title:
--   Stack-based interval bisection with an inlined word-RAM interval test
-- statement:
--   Let an interval test be implemented by a bounded word-RAM routine that preserves a small reserved stack. A single fixed loop, independent of the depth or text size, tests exactly the same nonempty intervals and writes the same positions, in the same order, as recursive bisection. The stack holds at most the initial depth plus one three-word entries. With a test budget B and Q calls in the recursive trace the command count is at most 6+(B+17)Q. The linked binary preserves the caller's protected data, input and coin cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, occurrence-sensitive recovery by recursively testing intervals.

import Definitions.hex_53.hex_1d.Def_DynApproxIdx_Main_ReportingIntervals
import Definitions.hex_33.hex_19.Def_DynApproxIdx_Main_NativeSeedProbe
namespace DynApproxIdx.Main.NativeIntervalTraversal
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def baseCell := 155
def topCell := 156
def ctrl (x : ℕ) := Expr.load (.lit x)
def ptr := ctrl topCell
def fromTop (n : ℕ) := Expr.load (ptr-Expr.lit n)
def fuel := fromTop 3
def lower := fromTop 2
def width := fromTop 1
def pop := Cmd.store (.lit topCell) (ptr-3)
def leaf := Cmd.seq (.write lower) pop
def push := cmds [.set 57 (fuel-1),.set 58 lower,.set 59 (width/2),.set 60 width,
  .store (ptr-3) (reg 57),.store (ptr-2) (reg 58+reg 59),.store (ptr-1) (reg 60-reg 59),
  .store ptr (reg 57),.store (ptr+1) (reg 58),.store (ptr+2) (reg 59),.store (.lit topCell) (ptr+3)]
def positive := Cmd.ifLt 0 fuel (.ifLt 1 width push leaf) leaf
def testArgs := Cmd.seq (.set 50 lower) (.set 51 (lower+(width-1)))
def node (oracle : Cmd) := Cmd.seq testArgs (.seq oracle (.ifLt 0 (reg 22) positive pop))
def walk (oracle : Cmd) := Cmd.whileLt (ctrl baseCell) ptr (node oracle)
def start := cmds [.store ptr (reg 57),.store (ptr+1) (reg 50),.store (ptr+2) (reg 51),.store (.lit topCell) (ptr+3)]
def program (oracle : Cmd) := Cmd.ifLt 0 (reg 51) (.seq start (walk oracle)) .skip

structure Job where
  fuel : ℕ
  lo : ℕ
  width : ℕ
def Job.right (j : Job) := Job.mk (j.fuel-1) (j.lo+j.width/2) (j.width-j.width/2)
def Job.left (j : Job) := Job.mk (j.fuel-1) j.lo (j.width/2)
def Job.stored (j : Job) (top : ℕ) (m : ℕ→ℕ) := m top=j.fuel ∧ m (top+1)=j.lo ∧ m (top+2)=j.width
def stackAt (base : ℕ) (m : ℕ→ℕ) : List Job→Prop
  | []=>True
  | j::rest=>j.stored (base+3*rest.length) m ∧ stackAt base m rest
def state (base : ℕ) (stack : List Job) (s : NatState) :=
  s.mem baseCell=base ∧ s.mem topCell=base+3*stack.length ∧ stackAt base s.mem stack

def regs : Finset ℕ := {22,50,51,57,58,59,60}
def area (base slots a : ℕ) := a∈regs ∨ a=topCell ∨ (base ≤ a ∧ a<base+3*slots)
def Supported (I : NatState→Prop) (base slots : ℕ) := ∀s d,I s → (∀a,¬area base slots a → d.mem a=s.mem a) → I d
def frame (keep : ℕ→Prop) (s d : NatState) := ∀a,keep a → d.mem a=s.mem a

/-- The selected interval tester returns one Boolean and preserves the
pending traversal stack, its two control words, and the caller's data. -/
def Oracle (R base slots bound budget : ℕ) (code : Cmd) (test : ℕ→ℕ→Bool) (I : NatState→Prop) (keep : ℕ→Prop) :=
  ∀ (s : NatState) (lo hi : ℕ),I s → s.mem 50=lo → s.mem 51=hi → lo ≤ hi → hi<bound →
    ∃ k d,k ≤ budget ∧ BEval R code s k d ∧ d.mem 22=(if test lo hi then 1 else 0) ∧ I d ∧
      d.input=s.input ∧ d.output=s.output ∧ frame keep s d ∧
      ∀ a,a=baseCell ∨ a=topCell ∨ (base ≤ a ∧ a<base+3*slots) → d.mem a=s.mem a
def initial (base f lo wid : ℕ) (s : NatState) := state base [] s ∧ s.mem 57=f ∧ s.mem 50=lo ∧ s.mem 51=wid
def observe {w : ℕ} (c : DynBrooks.Config w) : NatState := ⟨fun i=>(c.mem i).toNat,c.input,c.output⟩
def Observable (I : NatState→Prop) := ∀s d,I s → (∀j,Outside 64 j → d.mem j=s.mem j) → d.input=s.input → d.output=s.output → I d

/-- At most one deferred right child is stored per active depth. Each
tested interval incurs at most seventeen administrative commands. -/
def TraversalSpec : Prop :=
  ∀ (R base slots bound budget f lo wid : ℕ) (code : Cmd) (test : ℕ→ℕ→Bool) (I : NatState→Prop) (protect : ℕ→Prop),
    160 ≤ base → base+3*slots<R → bound<R → f+1 ≤ slots → lo+wid ≤ bound → code.room →
    Supported I base slots → Observable I → (∀z,protect z → ¬area base slots z ∧ Outside 64 z) →
    Oracle R base slots bound budget code test I protect →
    let cmd:=program code
    let ans:=ReportingIntervals.bisect test f lo wid
    let pay:=6+(budget+17)*ans.2
    cmd.room ∧
    (∀s : NatState,initial base f lo wid s → I s → ∃ k d,k ≤ pay ∧ BEval R cmd s k d ∧ state base [] d ∧
      d.input=s.input ∧ d.output=s.output++ans.1 ∧ I d ∧ frame protect s d) ∧
    (∀ (σ w : ℕ),R=cap σ → 8*(cmd.degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : DynBrooks.Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : DynBrooks.Config w),c.pc=pc → At P pc (cmd.emit.code pc) →
      initial base f lo wid (observe c) → I (observe c) →
      ∃ k,k ≤ (cmd.emit.size+2)*pay ∧ let d:=DynBrooks.run P ω c k
        d.pc=pc+cmd.emit.size ∧ state base [] (observe d) ∧ d.input=c.input ∧ d.output=c.output++ans.1 ∧ I (observe d) ∧
        frame protect (observe c) (observe d) ∧ (∀i<k,¬DynBrooks.IsCompleted P (DynBrooks.run P ω c i)) ∧
        ∀i ≤ k,(DynBrooks.run P ω c i).coinPos=c.coinPos ∧ usedCells (DynBrooks.run P ω c i) ≤ usedCells c+i)

end DynApproxIdx.Main.NativeIntervalTraversal


