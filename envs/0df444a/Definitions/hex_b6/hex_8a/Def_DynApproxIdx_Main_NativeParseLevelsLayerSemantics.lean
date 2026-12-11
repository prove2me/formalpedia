-- Prove2me | Definitions.hex_b6.hex_8a.Def_DynApproxIdx_Main_NativeParseLevelsLayerSemantics
-- name    : DynApproxIdx_Main_NativeParseLevelsLayerSemantics
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T16:22:44.850254+00:00
-- url     : https://prove2.me/theorems/b68ac34e-33a0-5fcd-9c96-ec34a30f0cc6
-- title:
--   Connect a sound parse image to one abstract edit-layer repair
-- statement:
--   A candidate plan tied to one tree of a sound parse image realizes the abstract one-level edit: its concrete patch equals the level-step patch, its replacement tree is the level-step result, and it preserves applicability of the remaining edit with the level-specific length bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_d6.hex_1a.Def_DynApproxIdx_Main_NativeParseLevelsAlignedPlan

namespace DynApproxIdx.Main.NativeParseLevelsLayerSemantics
open FixedScaleController DirectoryParseRepair NativeEditLayerMeaning
open NativeParseLevelsSoundAdvance NativeExecuteEditLayer
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable NativeParseLevels NativeNumericFormation MeasuredSequence

/-- Combining the persistent image's sound tree with the explicit edit alignment identifies the
plan's concrete splice with the abstract one-level parse repair. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s : NatState)
    (j : ℕ) (p : Plan) (edit : LocalParseSplice.Patch),
    ImageWithSound ops arenas D H top U rows xs dones decs names s → j < H →
    p.op = ops j → p.current.original = xs j → p.decode = decs j →
    p.current.cut = edit.start → p.beforeTokens = edit.old → p.afterTokens = edit.new →
    p.before.length = edit.old.length → p.current.remove = edit.old.length →
    p.current.rows.map (fun r => p.decode r.2) = edit.new →
    let t := asMeasured p p.current.original
    let step := LocalParseSplice.levelStep p.op t edit
    p.patch = step.2 ∧ asMeasured p p.current.result = step.1 ∧
      (∀ x y, LocalParseSplice.applies edit x y → x = flatten t →
        p.patch.old.length ≤ edit.old.length + 2 ∧ p.patch.new.length ≤ edit.new.length + 2 ∧
        LocalParseSplice.applies p.patch (p.op.apply x) (p.op.apply y))
end DynApproxIdx.Main.NativeParseLevelsLayerSemantics


