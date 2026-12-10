-- Prove2me | Definitions.hex_65.hex_ba.Def_DynApproxIdx_Main_NativeApproximateWindow
-- name    : DynApproxIdx_Main_NativeApproximateWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T09:31:53.47592+00:00
-- url     : https://prove2.me/theorems/65ba8dea-9710-5302-ac97-abf9c1851487
-- title:
--   Physical short-window reporting into an ordered buffer
-- statement:
--   For a pattern longer than the error budget and a clipped window at most the pattern length plus three budgets wide, the machine returns the exact window-start set in increasing order without duplicates. It tests at most four times the budget plus one candidate starts. Each candidate costs one native bounded matcher call and constant overhead, and the output occupies one word per reported start.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9: verify the admissible starts of a bounded window using LCE-backed approximate matching. The ternary loop is a concrete implementation of the three bounded edit successors.

import Definitions.hex_5c.hex_c1.Def_DynApproxIdx_Main_NativeApproximateStart

namespace DynApproxIdx.Main.NativeApproximateWindow
open NativeLiteralSliceEqual NativeApproximateStart NativeApproximatePath NativeFragmentSplit RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def last (m k lo hi:ℕ) := if lo+(m-k)≤hi then hi-(lo+(m-k))+1 else 0
def initial := stores [(30,reg 60),(31,reg 62),(32,reg 63),(33,reg 61),(35,0)]
def setLength := Cmd.ifLt (reg 63) (reg 61+(reg 62-reg 60)) (NativeApproximateStart.put 34 0)
  (NativeApproximateStart.put 34 (reg 63-(reg 61+(reg 62-reg 60))+1))
def loadJob := assigns [(19,0),(20,get 33),(62,get 31),(63,get 32-get 33),(60,get 30),(61,0)]
def outPtr := reg 37+40+get 35
def report := Cmd.ifLt 0 (reg 6) (.seq (.store outPtr (get 33)) (NativeApproximateStart.put 35 (get 35+1))) .skip
def advance := stores [(33,get 33+1),(34,get 34-1)]
def step := Cmd.seq loadJob (.seq NativeApproximateStart.program (.seq report advance))
def loop := Cmd.whileLt 0 (get 34) step
def program := Cmd.seq initial (.seq setLength (.seq loop (.set 6 (get 35))))

def good (k:ℕ) (P T:List ℕ) (kind:QKind) (hi i:ℕ):Bool :=
  decide (0<(ShortWindow.visit (ShortWindow.canEdit kind) (fun p q=>(reads P T p q,0)) k 0 i P.length (hi-i)).score)
def answers (k:ℕ) (P T:List ℕ) (kind:QKind) (lo hi:ℕ) := (ShortWindow.candidates P.length k lo hi).filter (good k P T kind hi)
def buffer (mem:ℕ→ℕ) (root:ℕ) (xs:List ℕ) := ∀i:Fin xs.length,mem (root+i.val)=xs[i]
def within (q k j:ℕ) := j<q+10 ∨ q+40+(4*k+1)≤j
def work (m k:ℕ) (rows:List Round) (kind:QKind) := (4*k+1)*(NativeApproximateStart.work m k rows (ShortWindow.canEdit kind)+15)+9
structure Args (s:NatState) (k m lo hi:ℕ) : Prop where
  credit:s.mem 60=k
  lower:s.mem 61=lo
  pattern:s.mem 62=m
  upper:s.mem 63=hi

def MatchesWindow : Prop :=
  ∀ (k:ℕ) (P T:List ℕ) (kind:QKind) (lo hi:ℕ),k<P.length → hi≤T.length → hi-lo≤P.length+3*k →
    (answers k P T kind lo hi).Nodup ∧ (answers k P T kind lo hi).toFinset=windowStarts k P T kind lo hi

def Natural : Prop :=
  (∀ (R q da db ta tb k lo hi:ℕ) (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (P T:List ℕ) (rows:List Round) (kind:QKind) (s:NatState),
    128≤q → q+40+(4*k+1)<R → da<R → db<R → rows.length<R → lo<R → paths (ShortWindow.canEdit kind) k<R →
    k<P.length → hi≤T.length → hi-lo≤P.length+3*k →
    Directory R q ta tb name inv s.mem da db (P.map ParseSymbol.letter) (T.map ParseSymbol.letter) rows →
    Anchor s da db q ta tb rows.length (ShortWindow.canEdit kind) → Args s k P.length lo hi →
    let out:=answers k P T kind lo hi
    ∃ (i:ℕ) (z:NatState),i≤work P.length k rows kind ∧ BEval R program s i z ∧ z.mem 6=out.length ∧ buffer z.mem (q+40) out ∧
      z.input=s.input ∧ z.output=s.output ∧ ∀j,j∉NativeApproximatePath.scratch → within q k j → z.mem j=s.mem j) ∧ program.room

def Physical : Prop :=
  ∀ (σ bits q da db ta tb k lo hi:ℕ) (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (P T:List ℕ) (rows:List Round) (kind:QKind) (s:NatState),
    128≤q → q+40+(4*k+1)<cap σ → da<cap σ → db<cap σ → rows.length<cap σ → lo<cap σ → paths (ShortWindow.canEdit kind) k<cap σ →
    k<P.length → hi≤T.length → hi-lo≤P.length+3*k →
    Directory (cap σ) q ta tb name inv s.mem da db (P.map ParseSymbol.letter) (T.map ParseSymbol.letter) rows →
    Anchor s da db q ta tb rows.length (ShortWindow.canEdit kind) → Args s k P.length lo hi → (8*(program.degree+1))*Nat.clog 2 (σ+3)≤bits →
    ∀ (code:DynBrooks.Program) (η:ℕ→BitVec bits) (pc:ℕ) (c:DynBrooks.Config bits),c.pc=pc → At code pc (program.emit.code pc) → Matches s (view c) →
    let out:=answers k P T kind lo hi
    ∃ t,t≤(program.emit.size+2)*work P.length k rows kind ∧ let d:=DynBrooks.run code η c t
      d.pc=pc+program.emit.size ∧ (d.mem 6).toNat=out.length ∧ buffer (fun j=>(d.mem j).toNat) (q+40) out ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀j,Outside 64 j → j∉NativeApproximatePath.scratch → within q k j → d.mem j=c.mem j) ∧
      (∀j<t,¬DynBrooks.IsCompleted code (DynBrooks.run code η c j)) ∧ ∀j≤t,(DynBrooks.run code η c j).coinPos=c.coinPos ∧ usedCells (DynBrooks.run code η c j)≤usedCells c+j

end DynApproxIdx.Main.NativeApproximateWindow


