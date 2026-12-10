-- Prove2me | Definitions.hex_bd.hex_c1.Def_DynApproxIdx_Main_NativeRawSearch
-- name    : DynApproxIdx_Main_NativeRawSearch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:39:14.096663+00:00
-- url     : https://prove2.me/theorems/bdc17e1b-bbfa-52d3-8a53-a630f4e4af52
-- title:
--   Execute an exact exhaustive fallback query over raw arrays
-- statement:
--   The RAM enumerates the starts in increasing order and writes one or all true occurrences as requested, using the same restart workspace at every candidate.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e6.hex_a9.Def_DynApproxIdx_Main_NativeRawApproximateStart
import Definitions.hex_b5.hex_5d.Def_DynApproxIdx_Main_AnchorRAM

namespace DynApproxIdx.Main.NativeRawSearch
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeFragmentSplit (assigns)
open NativeApproximatePath (reads paths)
open ShortWindow (canEdit)

def hit (k : ℕ) (P T : List ℕ) (κ : QKind) (i : ℕ) : Bool :=
  decide (0 < (ShortWindow.visit (canEdit κ) (fun p q=>(reads P T p q,0)) k 0 i P.length (T.length-i)).score)

def matchesFrom (k : ℕ) (P T : List ℕ) (κ : QKind) (i fuel : ℕ) : List ℕ :=
  (List.range' i fuel).filter (hit k P T κ)

def answersFrom (k : ℕ) (P T : List ℕ) (κ : QKind) (i fuel : ℕ) : List ℕ :=
  let hitsList := matchesFrom k P T κ i fuel
  if reportingKind κ then hitsList else hitsList.take 1

def prepare := assigns [(19,0),(20,reg 3),(62,reg 1),(63,reg 2-reg 3),(60,reg 0),(61,0)]
def reportHit := Cmd.seq (.write (reg 3)) (.ifLt 0 (reg 4) (incr 3) (.set 3 (reg 2+1)))
def publish := Cmd.ifLt 0 (reg 6) reportHit (incr 3)
def step := Cmd.seq prepare (.seq NativeRawApproximateStart.program publish)
def loop := Cmd.whileLt (reg 3) (reg 2+1) step
def program := Cmd.seq (.set 3 0) loop
def work (m n k : ℕ) (κ : QKind) := (NativeRawApproximateStart.work m k (canEdit κ)+14)*(n+1)+2

structure Args (s : NatState) (k m n : ℕ) (report : Bool) : Prop where
  credit : s.mem 0=k
  pattern : s.mem 1=m
  text : s.mem 2=n
  reportAll : s.mem 4=(if report then 1 else 0)

def scratch := insert 3 NativeRawApproximatePath.scratch

def Natural : Prop :=
  (∀ (R tmp a b k : ℕ) (P T : List ℕ) (κ : QKind) (s : NatState),
    128 ≤ tmp → tmp+28 < R → k < R → paths (canEdit κ) k < R →
    NativeRawApproximateStart.Ready R tmp a b P T (canEdit κ) s → Args s k P.length T.length (reportingKind κ) →
    ∃ (i : ℕ) (d : NatState), i ≤ work P.length T.length k κ ∧ BEval R program s i d ∧
      d.input=s.input ∧ d.output=s.output++answersFrom k P T κ 0 (T.length+1) ∧
      (∀j,j ∉ scratch → (j < tmp+10 ∨ tmp+28 ≤ j) → d.mem j=s.mem j) ∧
      NativeRawApproximateStart.Ready R tmp a b P T (canEdit κ) d) ∧ program.room

def Physical : Prop :=
  ∀ (σ bits tmp a b k : ℕ) (P T : List ℕ) (κ : QKind) (s : NatState),
    128 ≤ tmp → tmp+28 < cap σ → k < cap σ → paths (canEdit κ) k < cap σ →
    NativeRawApproximateStart.Ready (cap σ) tmp a b P T (canEdit κ) s → Args s k P.length T.length (reportingKind κ) →
    (8*(program.degree+1))*Nat.clog 2 (σ+3) ≤ bits →
    ∀ (R : DynBrooks.Program) (η : ℕ→BitVec bits) (pc : ℕ) (c : DynBrooks.Config bits),
      c.pc=pc → At R pc (program.emit.code pc) → Matches s (view c) →
      ∃ (t : ℕ) (out : List ℕ), t ≤ (program.emit.size+2)*work P.length T.length k κ ∧ AnswerOK k P T out κ ∧
        let d:=DynBrooks.run R η c t
        d.pc=pc+program.emit.size ∧ d.input=c.input ∧ d.output=c.output++out ∧
        (∀j,Outside 64 j → j ∉ scratch → (j < tmp+10 ∨ tmp+28 ≤ j) → d.mem j=c.mem j) ∧
        (∀j<t,¬DynBrooks.IsCompleted R (DynBrooks.run R η c j)) ∧
        ∀j≤t,(DynBrooks.run R η c j).coinPos=c.coinPos ∧ usedCells (DynBrooks.run R η c j)≤usedCells c+j

end DynApproxIdx.Main.NativeRawSearch


