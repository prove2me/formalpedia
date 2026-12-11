-- Prove2me | Definitions.hex_28.hex_43.Def_DynApproxIdx_Main_NativeParseLevelsCompilerPlanNoLetter
-- name    : DynApproxIdx_Main_NativeParseLevelsCompilerPlanNoLetter
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T22:04:00.643961+00:00
-- url     : https://prove2.me/theorems/284309e2-fe02-5eef-8b0b-e22e09d9288f
-- title:
--   The non-letter compiled edit input yields an aligned edit plan
-- statement:
--   A strengthened persistent parse image supplies the non-letter key invariant needed by the measured edit compiler. Given the remaining physical compiler conditions and the concrete splice alignment facts, the compiler input can be assembled and used to construct an edit-layer plan aligned with that splice.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_c2.hex_e2.Def_DynApproxIdx_Main_NativeParseLevelsCompilerInputNoLetter
import Definitions.hex_e1.hex_6e.Def_DynApproxIdx_Main_NativeParseLevelsPlanSeed

namespace DynApproxIdx.Main.NativeParseLevelsCompilerPlanNoLetter
open DynBrooks DirectoryParseRepair FixedScaleController NativeParseLevels NativeParseLevelsNoLetter
open NativeParseLevelsPlanSeed NativeParseLevelsCompilerInputNoLetter NativeNumericFormation
open NativeEditDirectoryStep NativeExecuteEditLayer NativeFinishEditPatch NativeMeasuredSplice
open OrderedNameTable RangeTree.RAM MeasuredParseEndpoints

/-- The non-letter image invariant supplies the selected dictionary's source-kind premise;
the edit's remaining physical facts assemble the directory input, from which the aligned plan
is seeded. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (state : NatState)
    (j : ℕ) (op : FragmentPass) (a : Arena) (q : ℕ) (row : PassRow)
    (x : OrderedNameTable.Table) (i n bitBase : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool)
    (rs : List NativeReplacementTree.Row) (old : Finset ℕ) (radix root bank : ℕ)
    (decode : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) (oldMiddle newMiddle : ℕ)
    (before after : List ℕ) (beforeTokens afterTokens : MeasuredParseEndpoints.Tokens)
    (dictionary : OrderedNameTable.Table) (vocabulary : List ParseSymbol)
    (edit : LocalParseSplice.Patch),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names state →
    j < H → op = ops j → a = arenaAt ops arenas j → row = rows j → x = xs j →
    old = doneAt ops dones j → decode = decs j →
    DirectoryParseRepair.before j H D top U i n q rs.length row state.mem →
    DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) old →
    a.jobs = 67*U → bitBase = DirectoryParseRepair.sideBase U H row →
    PhysicalInput (NativeParseInfo.kind op) a top q bitBase
      x i n width side rs old state →
    i = edit.start → beforeTokens = edit.old → afterTokens = edit.new →
    before.length = edit.old.length → n = edit.old.length →
    rs.map (fun r => decode r.2) = edit.new →
    ∃ p : NativeExecuteEditLayer.Plan,
      p = NativeParseLevelsPlanSeed.make op a j H D top U row x i n width side rs old
        radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary ∧
      NativeEditLayerMeaning.Aligned p edit ∧
      DirectoryParseRepair.Input (NativeParseInfo.kind p.op) p.current.arena p.current.pass
        p.current.layers p.current.table p.current.top p.current.U q p.current.row p.current.original
        p.current.cut p.current.remove p.current.widths p.current.sides p.current.rows p.current.old state
end DynApproxIdx.Main.NativeParseLevelsCompilerPlanNoLetter


