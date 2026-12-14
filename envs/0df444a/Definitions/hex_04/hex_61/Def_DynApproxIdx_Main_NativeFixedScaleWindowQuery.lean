-- Prove2me | Definitions.hex_04.hex_61.Def_DynApproxIdx_Main_NativeFixedScaleWindowQuery
-- name    : DynApproxIdx_Main_NativeFixedScaleWindowQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:31:33.634763+00:00
-- url     : https://prove2.me/theorems/0461ecba-6b3d-57d6-8a03-2c620447cee3
-- title:
--   Fixed-scale RAM search and output for a bounded range of starts
-- statement:
--   Suppose the text and pattern have valid parse directories, the query header contains their lengths and kind, and the workspace and word bounds hold. For a residual query with
--   $$k<|P|,\qquad |T|\le |P|+3k,$$
--   one fixed RAM program reads the saved arguments and reports a correct answer for each of the four query kinds. The trace preserves input, the coin cursor and protected memory. Its execution time and number of occupied cells at every prefix satisfy the stated bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_54.hex_24.Def_DynApproxIdx_Main_NativeRunOverhangWindow
import Definitions.hex_c4.hex_00.Def_DynApproxIdx_Main_NativePublishQueryTerminal
import Definitions.hex_38.hex_b7.Def_DynApproxIdx_Main_FixedScaleQueryArena

namespace DynApproxIdx.Main.NativeFixedScaleWindowQuery
open DynBrooks RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLiteralSliceEqual (Directory Round)
open FixedScaleController (header setAll)
open FixedScaleQueryArena (frame)
open NativeQueryInputHeader (lengthCell tagCell)

/-- The matcher scratch follows the 32 words of the transient parse frame. -/
def space (U H : ℕ) := frame U H+32

/-- Derive the two directories and terminals from the live query frame.
Read the saved query fields before the matcher reuses register 63. -/
def values : List (ℕ×Expr) :=
  [(16,72*(reg 63/80)),(17,.lit FixedScaleController.directory),
   (18,.load (.lit (header+5))),(37,reg 63+32),(42,reg 63+29),
   (59,.lit NativePublishTerminalParse.terminal),
   (31,.bin .div (.bin .sub (.load (.lit tagCell)) 2) 2),
   (60,.load (.lit header)),(61,0),(62,.load (.lit lengthCell)),(63,.load (.lit (header+3)))]

def setup := setAll values
def report := Expr.bin .mod (.load (.lit tagCell)) 2
def emit := Cmd.ifLt 0 report (NativeEmitQueryBuffer.program true) (NativeEmitQueryBuffer.program false)
def program := Cmd.seq setup (.seq NativeApproximateWindow.program emit)
def work (m k : ℕ) (rows : List Round) (κ : QKind) :=
  11+(NativeApproximateWindow.work m k rows κ+(1+(3*(4*k+1)+4)))

/-- The window routine uses the actual header and directory words.
The size condition ensures at most 4*k+1 possible starts. -/
structure Input (R U H k : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (P T : List ℕ) (rows : List Round) (κ : QKind) (s : NatState) : Prop where
  arena : 256 ≤ U ∧ 82*FixedScaleQueryArena.limit U H+32 < R
  sizes : k<P.length ∧ P.length≤U ∧ T.length<R ∧ T.length≤P.length+3*k
  paths : NativeApproximatePath.paths (ShortWindow.canEdit κ) k<R
  height : rows.length=H
  frameAt : s.mem 63=frame U H
  head : s.mem header=k ∧ s.mem (header+3)=T.length ∧ s.mem (header+5)=H
  saved : s.mem lengthCell=P.length ∧ s.mem tagCell=2+κ.code
  parse : Directory R (space U H) (NativePublishQueryTerminal.cell (frame U H))
    NativePublishTerminalParse.terminal name inv s.mem (FixedScaleQueryArena.directory U H)
    FixedScaleController.directory (P.map ParseSymbol.letter) (T.map ParseSymbol.letter) rows

def Natural : Prop :=
  ∀ (R U H k : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (P T : List ℕ) (rows : List Round) (κ : QKind) (s : NatState),
    Input R U H k name inv P T rows κ s →
    ∃ (cost : ℕ) (d : NatState) (out : List ℕ),cost≤work P.length k rows κ ∧
      BEval R program s cost d ∧ AnswerOK k P T out κ ∧ d.input=s.input ∧
      d.output=s.output++out ∧ ∀j,128≤j → NativeApproximateWindow.within (space U H) k j → d.mem j=s.mem j

def Physical : Prop :=
  ∀ (σ w U H k : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (P T : List ℕ) (rows : List Round) (κ : QKind) (s : NatState),
    Input (cap σ) U H k name inv P T rows κ s →
    8*(program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    ∀ (R : Program) (η : ℕ→BitVec w) (pc : ℕ) (c : Config w),
      c.pc=pc → At R pc (program.emit.code pc) → Matches s (view c) →
      ∃ (cost : ℕ) (out : List ℕ),cost≤(program.emit.size+2)*work P.length k rows κ ∧
        AnswerOK k P T out κ ∧ let d:=run R η c cost
        d.pc=pc+program.emit.size ∧ d.input=c.input ∧ d.output=c.output++out ∧
        (∀j,128≤j → NativeApproximateWindow.within (space U H) k j → d.mem j=c.mem j) ∧
        (∀i<cost,¬IsCompleted R (run R η c i)) ∧
        ∀i≤cost,(run R η c i).coinPos=c.coinPos ∧ usedCells (run R η c i)≤usedCells c+i

def Spec := Natural ∧ program.room ∧ Physical
end DynApproxIdx.Main.NativeFixedScaleWindowQuery


