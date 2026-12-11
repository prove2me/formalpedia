-- Prove2me | Definitions.hex_d6.hex_1a.Def_DynApproxIdx_Main_NativeParseLevelsAlignedPlan
-- name    : DynApproxIdx_Main_NativeParseLevelsAlignedPlan
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T16:15:38.064079+00:00
-- url     : https://prove2.me/theorems/d61a9c1d-c3e7-5ae2-98b0-51109e412e28
-- title:
--   Derive measured edit-plan alignment from a sound parse image
-- statement:
--   For a candidate pass plan whose source tree and decoder match one level of a sound persistent parse image, measured-tree soundness and flattening follow from the image. Only the edit coordinates, token windows, and replacement-row equality remain as explicit premises.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_c2.hex_bd.Def_DynApproxIdx_Main_NativeParseLevelsSoundAdvance
import Definitions.hex_2c.hex_f3.Def_DynApproxIdx_Main_NativeDecodeEditTree

namespace DynApproxIdx.Main.NativeParseLevelsAlignedPlan
open FixedScaleController DirectoryParseRepair NativeEditFringes NativeNumericFormation
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable NativeParseLevels
open NativeParseLevelsSoundAdvance NativeParseLevelsSound NativeExecuteEditLayer
open NativeEditLayerMeaning NativeDecodeEditTree

/-- A candidate layer plan that points at the selected image tree and decoder inherits the
measured-tree soundness and flattening facts from the persistent parse image. The remaining
premises are exactly the patch-coordinate and replacement-row alignment checks. -/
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
    Aligned p edit
end DynApproxIdx.Main.NativeParseLevelsAlignedPlan


