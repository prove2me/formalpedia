-- Prove2me | Definitions.hex_b4.hex_f6.Def_DynApproxIdx_Main_NativeGoodTextPatchSchedule
-- name    : DynApproxIdx_Main_NativeGoodTextPatchSchedule
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T08:47:40.650561+00:00
-- url     : https://prove2.me/theorems/b4f60b2f-6998-5513-82da-f30e2846a124
-- title:
--   Derive all edit patches from the maintained semantic parse image
-- statement:
--   When the persistent parse image decodes every stored level to the prescribed compression of the current text, any localized edit of that text determines the localized patch at every level. The schedule follows the old measured parse trees and propagates the edit through each run or half-compression pass.
-- source:
--   Dynamic Approximate Text Indexing, maintained parse-image invariant and edit propagation.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer
import Definitions.hex_38.hex_10.Def_DynApproxIdx_Main_NativeParsePatchSchedule
import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter

namespace DynApproxIdx.Main.NativeGoodTextPatchSchedule
open NativeGoodTextImage NativeParseLevelsNoLetter
open NativeExecuteEditLayer NativeFinishEditPatch NativeEditLayerMeaning
open NativeNumericFormation NativeMeasuredSplice NativeEditFringes DualPatchFringes
open OrderedNameTable MeasuredSequence MeasuredParseEndpoints
open FixedScaleController (PassRow)

/-- A plan shell lets the generic decoder theorem inspect a stored level without
asserting that any runtime edit plan has been constructed yet. -/
def shell (op : FragmentPass) (D H top U j : ℕ) (row : PassRow)
    (x : Table) (decode : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) : Plan :=
  { current :=
      { mode := NativeParseInfo.kind op
        arena := ⟨0,0,0,0,0,0⟩
        pass := j
        layers := H
        table := D
        top := top
        U := U
        source := row.source
        row := row
        original := x
        cut := 0
        remove := 0
        widths := fun _ => 0
        sides := fun _ => false
        rows := []
        old := ∅ }
    op := op
    radix := 0
    root := 0
    bank := 0
    decode := decode
    name := name
    oldMiddle := 0
    newMiddle := 0
    before := []
    after := []
    beforeTokens := []
    afterTokens := []
    dictionary := none
    vocabulary := [] }

def measuredAt (ops : ℕ → FragmentPass) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (j : ℕ) : Seq ParseSymbol Info :=
  NativeEditLayerMeaning.asMeasured
    (shell (ops j) D H top U j (rows j) (xs j) (decs j) (names j)) (xs j)

/-- The semantic parse image turns any localized raw-text edit into the complete
level-by-level abstract patch schedule. This is the semantic input required by,
but not itself, the RAM directory-repair constructor. -/
def Spec : Prop :=
  ∀ (w : ℕ) (D H top U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : NativeNumericFormation.Pass → NativeMeasuredSplice.Arena)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : NativeNumericFormation.Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (m : ℕ → BitVec w) (source : Tokens),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (NativeGoodPairedImage.state m) →
    (∀ j, j < H → NativeEditFringes.sequence (decs j)
      (DualPatchFringes.form (xs j)) = NativeGoodTextImage.levelText ops source j) →
    ∀ (after : Tokens) (initial : LocalParseSplice.Patch),
      LocalParseSplice.applies initial source after →
      ∀ j, j ≤ H →
        LocalParseSplice.applies
          (NativeParsePatchSchedule.patchAt ops
            (measuredAt ops D H top U rows xs decs names) initial j)
          (NativeGoodTextImage.levelText ops source j)
          (NativeGoodTextImage.levelText ops after j)

end DynApproxIdx.Main.NativeGoodTextPatchSchedule


