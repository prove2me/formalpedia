-- Prove2me | Definitions.hex_7a.hex_94.Def_DynApproxIdx_Main_NativePersistentLCS
-- name    : DynApproxIdx_Main_NativePersistentLCS
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:48:59.394406+00:00
-- url     : https://prove2.me/theorems/7a9487c7-5b63-58b3-a206-a1712d0d512d
-- title:
--   Bounded longest common suffix on two retained forward parse directories
-- statement:
--   Given two forward text versions and two exclusive endpoints, compute exactly the bounded common suffix length using the existing parse directories. On the reversed prefixes this is the bounded common prefix. It handles zero length, uses logarithmically many substring comparisons, and preserves the directories, external streams, and all memory outside the reused scratch area.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, reading the reversed left contexts of frozen text anchors without constructing reversed text versions.

import Definitions.hex_e8.hex_fd.Def_DynApproxIdx_Main_NativeLiteralSliceEqual
import Definitions.hex_57.hex_d5.Def_DynApproxIdx_Main_ErrataDivergence

namespace DynApproxIdx.Main.NativePersistentLCS
open NativeLiteralSliceEqual NativeFragmentSplit RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open ErrataDivergence (lcp)

def stage := assigns [(4,reg 23/2),(5,reg 22+reg 4+1),(27,reg 16),(28,reg 17),(29,reg 18),
  (32,reg 19-reg 5),(33,reg 19),(34,reg 20-reg 5),(35,reg 20)]
def afterProbe := Cmd.ifLt 0 (reg 30) (assigns [(22,reg 5),(23,reg 23-reg 4-1)]) (.set 23 (reg 4))
def step := Cmd.seq stage (.seq NativeLiteralSliceEqual.program afterProbe)
def loop := Cmd.whileLt 0 (reg 23) step
def program := Cmd.seq (assigns [(22,0),(23,reg 21)]) loop
def scratch := NativeLiteralSliceEqual.scratch ∪ ([4,5,22,23]:List ℕ).toFinset
def work (N:ℕ) (rs:List Round) := (NativeLiteralSliceEqual.work rs+14)*Nat.clog 2 (N+1)+3

/-- Two five-word parse directories in 16 and 17, their common pass count in
18, the two exclusive token ends in 19 and 20, and the maximum probe length in 21.
Register 37 selects reusable temporary storage. Registers 42 and 59 point to
the two terminal tag words. Register 22 receives the exact bounded longest common suffix. -/
structure Inputs (s:NatState) (da db q ta tb depth l r N:ℕ) : Prop where
  first:s.mem 16=da
  second:s.mem 17=db
  depth:s.mem 18=depth
  temp:s.mem 37=q
  topA:s.mem 42=ta
  topB:s.mem 59=tb
  left:s.mem 19=l
  right:s.mem 20=r
  limit:s.mem 21=N

def Natural : Prop :=
  (∀ (R q da db ta tb l r N:ℕ) (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (a b:List ℕ) (rs:List Round) (s:NatState),
    128≤q → q+19<R → da<R → db<R → rs.length<R → N<R → (N≤l ∧ l≤a.length) → (N≤r ∧ r≤b.length) →
    Directory R q ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs →
    Inputs s da db q ta tb rs.length l r N →
    ∃ (i:ℕ) (z:NatState),i≤work N rs ∧ BEval R program s i z ∧ z.mem 22=min N (lcp (a.take l).reverse (b.take r).reverse) ∧
      z.input=s.input ∧ z.output=s.output ∧ ∀j,j∉scratch → (j<q+10 ∨ q+19≤j) → z.mem j=s.mem j) ∧ program.room

def Physical : Prop :=
  ∀ (σ w q da db ta tb l r N:ℕ) (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (a b:List ℕ) (rs:List Round) (s:NatState),
    128≤q → q+19<cap σ → da<cap σ → db<cap σ → rs.length<cap σ → N<cap σ → (N≤l ∧ l≤a.length) → (N≤r ∧ r≤b.length) →
    Directory (cap σ) q ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs →
    Inputs s da db q ta tb rs.length l r N → (8*(program.degree+1))*Nat.clog 2 (σ+3)≤w →
    ∀ (P:DynBrooks.Program) (η:ℕ→BitVec w) (pc:ℕ) (c:DynBrooks.Config w),c.pc=pc → At P pc (program.emit.code pc) → Matches s (view c) →
    ∃ i,i≤(program.emit.size+2)*work N rs ∧ let d:=DynBrooks.run P η c i
      d.pc=pc+program.emit.size ∧ (d.mem 22).toNat=min N (lcp (a.take l).reverse (b.take r).reverse) ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀j,Outside 64 j → j∉scratch → (j<q+10 ∨ q+19≤j) → d.mem j=c.mem j) ∧
      (∀j < i,¬DynBrooks.IsCompleted P (DynBrooks.run P η c j)) ∧ ∀j ≤ i,(DynBrooks.run P η c j).coinPos=c.coinPos ∧ usedCells (DynBrooks.run P η c j)≤usedCells c+j

end DynApproxIdx.Main.NativePersistentLCS


