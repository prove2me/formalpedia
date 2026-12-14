-- Prove2me | Definitions.hex_ac.hex_7d.Def_DynApproxIdx_Main_NativeFinishWindowQuery
-- name    : DynApproxIdx_Main_NativeFinishWindowQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:34:59.851507+00:00
-- url     : https://prove2.me/theorems/ac7d462e-d56a-5a01-beb9-b5800a67f2be
-- title:
--   Bounded-range query reporting with transient parse cleanup
-- statement:
--   For a residual query on prepared text and pattern directories with $|T|\le |P|+3k$, the RAM program answers the requested one-occurrence or reporting query, restores its memory management arguments and clears the transient parse, companion, journal, cache and search regions. Its trace gives the stated time and prefix space bounds, and a frame specifying which heap cells are zero and which are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_04.hex_61.Def_DynApproxIdx_Main_NativeFixedScaleWindowQuery
import Definitions.hex_f3.hex_df.Def_DynApproxIdx_Main_NativeClearTransientParse

namespace DynApproxIdx.Main.NativeFinishWindowQuery
open DynBrooks RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLiteralSliceEqual (Round)
open FixedScaleController (header setAll)
open FixedScaleQueryArena (frame top limit journal companion)
open NativeFixedScaleWindowQuery (space)
open TemporarySideJournal (logAt cleanFoot)

/-- Register 6 still contains the transient allocator cursor after publication.
Save it above both directories before the matcher reuses the register. -/
def save := Cmd.store (reg 63+32) (reg 6)
def restoreValues : List (ℕ×Expr) :=
  [(44,.load (.lit (header+7))),(45,.load (.lit (header+5))),
   (46,(113+2*reg 45)*reg 44),(47,80*reg 46),
   (60,.load (reg 47+16)),(61,.bin .sub (reg 46) (3*reg 44)),
   (40,.bin .sub (reg 46) (reg 44)),(41,.load (reg 47+32)),(42,2*reg 46),(43,36*reg 46),
   (38,reg 47+32),(39,reg 47+32+41+4*Expr.load (.lit header))]
def restore := setAll restoreValues
def cleanup := Cmd.seq restore (.seq TemporarySideJournal.clear
  (.seq NativeClearTransientParse.clear NativeClearTransientParse.body))
def program := Cmd.seq save (.seq NativeFixedScaleWindowQuery.program cleanup)

def scratchLen (k : ℕ) := 41+4*k
def cleared (U H k hi : ℕ) (xs : List ℕ) (j : ℕ) : Prop :=
  cleanFoot (journal U H) xs j ∨
  (space U H ≤ j ∧ j < space U H+scratchLen k) ∨
  NativeClearTransientParse.InRange (top U H) hi (companion U H .runs) (companion U H .pairs) j

def cleanupTime (U H k hi : ℕ) (xs : List ℕ) :=
  12+((4*xs.length+1)+((3*scratchLen k+1)+(195*(hi-top U H)+9)))
def work (U H k hi m : ℕ) (xs : List ℕ) (rows : List Round) (κ : QKind) :=
  1+(NativeFixedScaleWindowQuery.work m k rows κ + cleanupTime U H k hi xs)

structure Journal (U H hi : ℕ) (xs : List ℕ) (s : NatState) : Prop where
  arena : top U H ≤ hi ∧ hi ≤ limit U H
  room : journal U H+xs.length ≤ top U H
  fields : s.mem (header+7)=U ∧ s.mem (frame U H+16)=journal U H+xs.length
  data : logAt (journal U H) xs s.mem
  entries : ∀j∈xs, FixedScaleQueryArena.tempSide U H 0 0 ≤ j ∧ j < journal U H

structure Input (R U H k hi : ℕ) (xs : List ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (P T : List ℕ) (rows : List Round) (κ : QKind) (s : NatState) : Prop where
  window : NativeFixedScaleWindowQuery.Input R U H k name inv P T rows κ s
  cursor : s.mem 6=hi
  log : Journal U H hi xs s

def Natural : Prop :=
  ∀ (R U H k hi : ℕ) (xs : List ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (P T : List ℕ) (rows : List Round) (κ : QKind) (s : NatState),
    Input R U H k hi xs name inv P T rows κ s →
    ∃ (cost : ℕ) (d : NatState) (out : List ℕ),cost≤work U H k hi P.length xs rows κ ∧
      BEval R program s cost d ∧ AnswerOK k P T out κ ∧ d.input=s.input ∧
      d.output=s.output++out ∧ ∀j,128≤j →
        (cleared U H k hi xs j → d.mem j=0) ∧ (¬cleared U H k hi xs j → d.mem j=s.mem j)

def Physical : Prop :=
  ∀ (σ w U H k hi : ℕ) (xs : List ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (P T : List ℕ) (rows : List Round) (κ : QKind) (s : NatState),
    Input (cap σ) U H k hi xs name inv P T rows κ s →
    8*(program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    ∀ (R : Program) (η : ℕ→BitVec w) (pc : ℕ) (c : Config w),
      c.pc=pc → At R pc (program.emit.code pc) → Matches s (view c) →
      ∃ (cost : ℕ) (out : List ℕ),cost≤(program.emit.size+2)*work U H k hi P.length xs rows κ ∧
        AnswerOK k P T out κ ∧ let d:=run R η c cost
        d.pc=pc+program.emit.size ∧ d.input=c.input ∧ d.output=c.output++out ∧
        (∀j,128≤j → (cleared U H k hi xs j → d.mem j=0) ∧
          (¬cleared U H k hi xs j → d.mem j=c.mem j)) ∧
        (∀i<cost,¬IsCompleted R (run R η c i)) ∧
        ∀i≤cost,(run R η c i).coinPos=c.coinPos ∧ usedCells (run R η c i)≤usedCells c+i

def Spec := Natural ∧ program.room ∧ Physical
end DynApproxIdx.Main.NativeFinishWindowQuery


