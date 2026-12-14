-- Prove2me | Definitions.hex_cc.hex_01.Def_DynApproxIdx_Main_NativeMeasuredQueryAnswer
-- name    : DynApproxIdx_Main_NativeMeasuredQueryAnswer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:52:36.508551+00:00
-- url     : https://prove2.me/theorems/cc018889-7194-52c0-806b-4e6d84a645ce
-- title:
--   Terminal publication and search on the actual measured directories
-- statement:
--   With shared measured parse rows, a successful terminal test and a live query journal, one fixed command publishes the terminal name, answers the residual query and clears the transient storage. The text may exceed the pattern length by at most three times the edit threshold. The trace establishes the output and cleanup frame within the given time and space bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_9e.hex_a8.Def_DynApproxIdx_Main_NativeMeasuredQueryTerminal
import Definitions.hex_ac.hex_7d.Def_DynApproxIdx_Main_NativeFinishWindowQuery
import Definitions.hex_d3.hex_c2.Def_DynApproxIdx_Main_NativeParseLevelsFrame

namespace DynApproxIdx.Main.NativeMeasuredQueryAnswer
open DynBrooks RangeTree.RAM
open NativeFramedQueryDirectoryStep (Layer LayerResult)
open NativeNumericFormation (Pass)
open NativeFaithfulExtend (vocName vocDec)
open NativeMeasuredQueryDirectory (EndRow QueryRow tree layer)
open NativeLiteralSliceEqual (Round)
open FixedScaleQueryArena (frame directory limit)
open FixedScaleController (header rowAddress PassRow)
open NativeQueryInputHeader (lengthCell tagCell)
open NativePublishQueryTerminal (cell)
open SignatureArena (observe)
open OrderedNameTable (Table)
open DirectoryParseRepair (highReady minSource)

def program := Cmd.seq NativePublishQueryTerminal.program NativeFinishWindowQuery.program
def work (U H k hi m : ℕ) (xs : List ℕ) (rs : List Round) (κ : QKind) :=
  3+NativeFinishWindowQuery.work U H k hi m xs rs κ

/-- This witness records the actual last layer before the level bump and
the accepted terminal test. The internal witness may use any word width. -/
def Last (R U H : ℕ) (V target : List ParseSymbol) (s : NatState) : Prop :=
  ∃ (w N : ℕ) (q : Layer) (mode : Pass) (η : ℕ→BitVec w) (c d : Config w)
    (names nodes root : ℕ) (done : Finset ℕ),
    LayerResult q (frame U H) N mode η c d names nodes root done V ∧
    q.arena.R=R ∧ q.next.D=directory U H ∧ q.next.row=H ∧
    (d.mem 6).toNat ≤ limit U H ∧ NativeMeasuredQueryTerminal.Preserved U H (observe d) s ∧
    NativeInternedParsePass.symbols mode q.sideSet q.input=target

/-- The measured directories and their shared parse vocabulary just before
the success handler reads the terminal. -/
def Levels (R U H : ℕ) (V : List ParseSymbol) (P T : List ℕ) (s : NatState) : Prop :=
  ∃ (B top : ℕ) (ops : ℕ → FragmentPass) (rows : ℕ → PassRow) (xs : ℕ → Table)
    (done : Pass → Finset ℕ),
    top≤U ∧ (∀mo,highReady (minSource FixedScaleController.directory H) (done mo)) ∧
    NativeParseLevels.Image ops (NativeParseLevelsInit.arenas R B (67*U) U H)
      FixedScaleController.directory H top U rows xs done (fun _=>vocDec V) (fun _=>vocName V) s ∧
    (∀j<H,(rows j).half=NativeLiteralSliceEqual.half (ops j) ∧
      (rows j).population=(layer ops T j).length ∧
      NativeFragmentEndpoint.words (vocDec V) (tree (xs j))=layer ops T j) ∧
    (∀j<H,QueryRow R U H j (ops j) (vocName V) (vocDec V) (layer ops P j) s) ∧
    EndRow R NativePublishTerminalParse.terminal (vocName V) (vocDec V) (layer ops T H) s ∧
    Last R U H V (layer ops P H) s

structure Input (R U H k hi : ℕ) (xs : List ℕ) (V : List ParseSymbol)
    (P T : List ℕ) (κ : QKind) (s : NatState) : Prop where
  arena : 256 ≤ U ∧ 82*limit U H+32<R
  sizes : k<P.length ∧ P.length≤U ∧ T.length<R ∧ T.length≤P.length+3*k
  paths : NativeApproximatePath.paths (ShortWindow.canEdit κ) k<R
  head : s.mem header=k ∧ s.mem (header+3)=T.length ∧ s.mem (header+5)=H
  saved : s.mem lengthCell=P.length ∧ s.mem tagCell=2+κ.code
  cursor : s.mem 6=hi
  log : NativeFinishWindowQuery.Journal U H hi xs s
  terminal : s.mem (rowAddress (directory U H) H+1)≤1
  levels : Levels R U H V P T s

def Spec : Prop :=
  program.room ∧
  ∀ (σ w U H k hi : ℕ) (xs : List ℕ) (V : List ParseSymbol) (P T : List ℕ)
    (κ : QKind) (s : NatState),
    Input (cap σ) U H k hi xs V P T κ s →
    8*(program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    ∀ (R : Program) (η : ℕ→BitVec w) (pc : ℕ) (c : Config w),
      c.pc=pc → At R pc (program.emit.code pc) → Matches s (view c) →
      ∃ (rs : List Round) (cost : ℕ) (out : List ℕ),rs.length=H ∧
        cost≤(program.emit.size+2)*work U H k hi P.length xs rs κ ∧
        AnswerOK k P T out κ ∧ let d:=run R η c cost
        d.pc=pc+program.emit.size ∧ d.input=c.input ∧ d.output=c.output++out ∧
        (∀j,128≤j → (NativeFinishWindowQuery.cleared U H k hi xs j → d.mem j=0) ∧
          (¬NativeFinishWindowQuery.cleared U H k hi xs j → j≠cell (frame U H) → d.mem j=c.mem j)) ∧
        (∀i<cost,¬IsCompleted R (run R η c i)) ∧
        ∀i≤cost,(run R η c i).coinPos=c.coinPos ∧ usedCells (run R η c i)≤usedCells c+i
end DynApproxIdx.Main.NativeMeasuredQueryAnswer


