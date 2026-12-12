-- Prove2me | Definitions.hex_27.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsTextLift
-- name    : DynApproxIdx_Main_NativeParseLevelsTextLift
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T03:20:47.401363+00:00
-- url     : https://prove2.me/theorems/270a17c8-d344-5709-8e8a-643432cbf7bf
-- title:
--   Carry the edited token sequence into the next parse level
-- statement:
--   An aligned repair changes a level tree to spell the post-edit token sequence and returns a patch of at most two extra tokens on each side for the next compression level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_41.hex_63.Def_DynApproxIdx_Main_NativeParseLevelsTextStep

namespace DynApproxIdx.Main.NativeParseLevelsTextLift
open DynBrooks NativeEditLayerMeaning NativeParseLevelsLayerSemantics
open NativeParseLevelsSoundAdvance NativeParseLevels
open FixedScaleController (PassRow)
open DirectoryParseRepair NativeNumericFormation NativeMeasuredSplice NativeExecuteEditLayer
open MeasuredParseEndpoints MeasuredSequence LocalParseSplice
open RangeTree.RAM OrderedNameTable

/-- A parse-level repair both preserves the edited leaf sequence and produces
the bounded local patch for the next compressed level. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (state : NatState)
    (j : ℕ) (p : Plan) (edit : LocalParseSplice.Patch) (before after : List ParseSymbol),
    ImageWithSound ops arenas D H top U rows xs dones decs names state → j < H →
    p.op = ops j → p.current.original = xs j → p.decode = decs j →
    Aligned p edit → applies edit before after →
    flatten (asMeasured p p.current.original) = before →
    flatten (asMeasured p p.current.result) = after ∧
    p.patch.old.length ≤ edit.old.length + 2 ∧
    p.patch.new.length ≤ edit.new.length + 2 ∧
    applies p.patch (p.op.apply before) (p.op.apply after)

end DynApproxIdx.Main.NativeParseLevelsTextLift


