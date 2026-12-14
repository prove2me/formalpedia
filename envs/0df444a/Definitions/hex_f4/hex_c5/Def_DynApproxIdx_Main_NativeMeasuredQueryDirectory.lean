-- Prove2me | Definitions.hex_f4.hex_c5.Def_DynApproxIdx_Main_NativeMeasuredQueryDirectory
-- name    : DynApproxIdx_Main_NativeMeasuredQueryDirectory
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:40:30.051724+00:00
-- url     : https://prove2.me/theorems/f4c5bfba-b6d7-52b3-b907-a7edefc0cd2e
-- title:
--   Paired query directory from persistent and transient measured parse trees
-- statement:
--   Let $H$ be the common parse height. Assume the persistent directory represents the successive text layers and the query rows retain their measured child pointers and summaries. With the same name map and partition schedule, and valid terminal identifiers for both parses, the machine memory represents a paired directory of exactly $H$ rounds for the literal-slice matcher.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_04.hex_61.Def_DynApproxIdx_Main_NativeFixedScaleWindowQuery
import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit

namespace DynApproxIdx.Main.NativeMeasuredQueryDirectory
open RangeTree.RAM OrderedNameTable
open NativeLiteralSliceEqual (Directory Round)
open FixedScaleController (PassRow rowAddress rowAt)
open FixedScaleQueryArena (frame)
open NativeFixedScaleWindowQuery (space)
open NativeMeasuredSplice (Arena Enough Result)
open NativeNumericFormation (Pass)

def layer (ops : ℕ → FragmentPass) (X : List ℕ) : ℕ → List ParseSymbol
  | 0 => X.map ParseSymbol.letter
  | j+1 => (ops j).apply (layer ops X j)

def tree (x : Table) := x.map SignatureArena.encode

/-- Child pointers and the nine summary words suffice after a measured tree has been built.
The parent tags, job stack, and registers may all be reused. -/
def Retained (a : Arena) (done : Finset ℕ) (u s : NatState) : Prop :=
  ∀p∈done, s.mem (p+5)=u.mem (p+5) ∧ s.mem (p+6)=u.mem (p+6) ∧
    ∀j<9,s.mem (MeasuredSpliceCompanion.base a.C p+10+j)=u.mem (MeasuredSpliceCompanion.base a.C p+10+j)

/-- A transient row comes with the actual measured splice result that produced its root. -/
def QueryRow (R U H j : ℕ) (op : FragmentPass) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (xs : List ParseSymbol) (s : NatState) : Prop :=
  ∃ (B depth lo allocated side : ℕ) (x : Table) (done : Finset ℕ) (u : NatState),
    let a:=FixedScaleQueryArena.arena R B U H depth (NativeParseInfo.kind op)
    Enough a ∧ lo+allocated ≤ a.limit ∧ Result (NativeParseInfo.kind op) a lo allocated x done u ∧
    (∀t∈x,PreparedParseContexts.faithful op inv name (SignatureArena.encode t)) ∧
    NativeFragmentEndpoint.words inv (tree x)=xs ∧
    rowAt s.mem (FixedScaleQueryArena.directory U H) j
      ⟨u.mem 54,xs.length,NativeLiteralSliceEqual.half op,side,a.C⟩ ∧
    Retained a done u s

/-- A terminal can be empty or contain one physical identifier. -/
def EndRow (R address : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (xs : List ParseSymbol) (s : NatState) : Prop :=
  ∃ids : List ℕ, ids.length≤1 ∧ s.mem address=NativePublishTerminalParse.codeOf ids ∧
    ids.map inv=xs ∧ ∀i∈ids,name (inv i)=i ∧ i+1<R

structure Input (R U H B top : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (ops : ℕ → FragmentPass) (rows : ℕ → PassRow) (xs : ℕ → Table) (done : Pass → Finset ℕ)
    (P T : List ℕ) (s : NatState) : Prop where
  scale : 256≤U
  image : NativeParseLevels.Image ops (NativeParseLevelsInit.arenas R B (67*U) U H)
    FixedScaleController.directory H top U rows xs done (fun _=>inv) (fun _=>name) s
  text : ∀j<H,(rows j).half=NativeLiteralSliceEqual.half (ops j) ∧
    (rows j).population=(layer ops T j).length ∧
    NativeFragmentEndpoint.words inv (tree (xs j))=layer ops T j
  query : ∀j<H,QueryRow R U H j (ops j) name inv (layer ops P j) s
  queryEnd : EndRow R (NativePublishQueryTerminal.cell (frame U H)) name inv (layer ops P H) s
  textEnd : EndRow R NativePublishTerminalParse.terminal name inv (layer ops T H) s

def Spec : Prop :=
  ∀ (R U H B top : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (ops : ℕ → FragmentPass) (rows : ℕ → PassRow) (xs : ℕ → Table) (done : Pass → Finset ℕ)
    (P T : List ℕ) (s : NatState),
    Input R U H B top name inv ops rows xs done P T s →
    ∃rs : List Round,rs.length=H ∧
      Directory R (space U H) (NativePublishQueryTerminal.cell (frame U H))
        NativePublishTerminalParse.terminal name inv s.mem (FixedScaleQueryArena.directory U H)
        FixedScaleController.directory (P.map ParseSymbol.letter) (T.map ParseSymbol.letter) rs
end DynApproxIdx.Main.NativeMeasuredQueryDirectory


