-- Prove2me | Definitions.hex_e1.hex_6e.Def_DynApproxIdx_Main_NativeParseLevelsPlanSeed
-- name    : DynApproxIdx_Main_NativeParseLevelsPlanSeed
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T16:31:24.10746+00:00
-- url     : https://prove2.me/theorems/e16efc70-03b7-5a6a-8ec0-c0318e348729
-- title:
--   Construct a parse edit plan from the directory repair input
-- statement:
--   The selected directory-repair input determines a level-local NativeExecuteEditLayer.Plan: its arena, pass, directory row, stored source tree, cut, removal, widths, side bits, replacement rows, and old placed set come directly from the compiler input. Under the stated vocabulary and patch equalities, the constructed plan is aligned with the persistent parse image and abstract edit.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_d6.hex_1a.Def_DynApproxIdx_Main_NativeParseLevelsAlignedPlan

namespace DynApproxIdx.Main.NativeParseLevelsPlanSeed
open FixedScaleController DirectoryParseRepair NativeParseLevelsSoundAdvance
open NativeParseLevels NativeExecuteEditLayer NativeFinishEditPatch NativeNumericFormation
open NativeParseLevelsAlignedPlan NativeEditLayerMeaning NativeMeasuredSplice MeasuredParseEndpoints
open OrderedNameTable RangeTree.RAM

/-- Build the edit-layer plan record from the concrete directory-repair input. The dictionary
and window arguments are the shared global and edit-window data used by the executor; all
level-local fields come from the selected directory row and compiler input. -/
def make (op : FragmentPass) (a : Arena) (j H D top U : ℕ) (row : PassRow)
    (x : OrderedNameTable.Table) (i n : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool)
    (rs : List NativeReplacementTree.Row) (old : Finset ℕ)
    (radix root bank : ℕ) (decode : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (oldMiddle newMiddle : ℕ) (before after : List ℕ) (beforeTokens afterTokens : Tokens)
    (dictionary : OrderedNameTable.Table) (vocabulary : List ParseSymbol) : Plan :=
  { current :=
      { mode := NativeParseInfo.kind op
        arena := a
        pass := j
        layers := H
        table := D
        top := top
        U := U
        source := row.source
        row := row
        original := x
        cut := i
        remove := n
        widths := width
        sides := side
        rows := rs
        old := old }
    op := op
    radix := radix
    root := root
    bank := bank
    decode := decode
    name := name
    oldMiddle := oldMiddle
    newMiddle := newMiddle
    before := before
    after := after
    beforeTokens := beforeTokens
    afterTokens := afterTokens
    dictionary := dictionary
    vocabulary := vocabulary }

/-- The concrete compiler input supplies a plan whose source row/tree and replacement rows
are aligned with the persistent image and incoming abstract edit. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (imageState : NatState)
    (j : ℕ) (op : FragmentPass) (a : Arena) (q : ℕ) (row : PassRow)
    (x : OrderedNameTable.Table) (i n : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool)
    (rs : List NativeReplacementTree.Row) (old : Finset ℕ) (state : NatState)
    (radix root bank : ℕ) (decode : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (oldMiddle newMiddle : ℕ) (before after : List ℕ) (beforeTokens afterTokens : Tokens)
    (dictionary : OrderedNameTable.Table) (vocabulary : List ParseSymbol)
    (edit : LocalParseSplice.Patch),
    ImageWithSound ops arenas D H top U rows xs dones decs names imageState →
    DirectoryParseRepair.Input (NativeParseInfo.kind op) a j H D top U q row x i n width side rs old state →
    j < H → op = ops j → a = arenaAt ops arenas j → row = rows j → x = xs j →
    old = doneAt ops dones j → decode = decs j →
    i = edit.start → beforeTokens = edit.old → afterTokens = edit.new →
    before.length = edit.old.length → n = edit.old.length →
    rs.map (fun r => decode r.2) = edit.new →
    ∃ p : Plan,
      p = make op a j H D top U row x i n width side rs old radix root bank decode name
        oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary ∧
      p.current.arena = arenaAt ops arenas j ∧ p.current.table = D ∧ p.current.pass = j ∧
      p.current.layers = H ∧ p.current.top = top ∧ p.current.U = U ∧ p.current.row = rows j ∧
      p.current.original = xs j ∧ p.current.old = doneAt ops dones j ∧
      p.decode = decs j ∧ p.op = ops j ∧ Aligned p edit ∧
      DirectoryParseRepair.Input (NativeParseInfo.kind p.op) p.current.arena p.current.pass
        p.current.layers p.current.table p.current.top p.current.U q p.current.row p.current.original
        p.current.cut p.current.remove p.current.widths p.current.sides p.current.rows p.current.old state
end DynApproxIdx.Main.NativeParseLevelsPlanSeed


