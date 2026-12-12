-- Prove2me | Definitions.hex_41.hex_63.Def_DynApproxIdx_Main_NativeParseLevelsTextStep
-- name    : DynApproxIdx_Main_NativeParseLevelsTextStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T03:16:54.176997+00:00
-- url     : https://prove2.me/theorems/4163a269-7d80-5cee-96ad-aa2fdddcf9c1
-- title:
--   Preserve the represented token sequence across a repaired parse level
-- statement:
--   When a level plan is aligned with the persistent parse and the abstract patch changes a token sequence from before to after, the repaired tree at that level has leaf sequence exactly after.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_b6.hex_8a.Def_DynApproxIdx_Main_NativeParseLevelsLayerSemantics

namespace DynApproxIdx.Main.NativeParseLevelsTextStep
open DynBrooks NativeEditLayerMeaning NativeParseLevelsLayerSemantics
open NativeParseLevelsSoundAdvance NativeParseLevels
open FixedScaleController (PassRow)
open DirectoryParseRepair
open NativeNumericFormation NativeMeasuredSplice NativeExecuteEditLayer
open MeasuredParseEndpoints MeasuredSequence LocalParseSplice
open RangeTree.RAM OrderedNameTable

/-- A locally repaired parse table still spells the edited token sequence: the
stored tree is the concrete realization of `levelStep`, whose leaf sequence is
the old sequence with the patch applied. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (state : NatState)
    (j : ℕ) (p : Plan) (edit : LocalParseSplice.Patch) (before after : List ParseSymbol),
    ImageWithSound ops arenas D H top U rows xs dones decs names state → j < H →
    p.op = ops j → p.current.original = xs j → p.decode = decs j →
    Aligned p edit → applies edit before after →
    flatten (asMeasured p p.current.original) = before →
    flatten (asMeasured p p.current.result) = after

end DynApproxIdx.Main.NativeParseLevelsTextStep


