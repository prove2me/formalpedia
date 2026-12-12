-- Prove2me | Definitions.hex_ed.hex_c8.Def_DynApproxIdx_Main_NativeGoodCanonicalEmptyParseInput
-- name    : DynApproxIdx_Main_NativeGoodCanonicalEmptyParseInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T15:23:12.138037+00:00
-- url     : https://prove2.me/theorems/edc8fe0a-deda-55d0-b051-67cf1f90562e
-- title:
--   Construct a prepared edit input from an empty parse image
-- statement:
--   If level zero of a sound non-letter parse image has no root, its parse table has empty endpoint contexts. A canonical prepared edit and relocated replacement windows, together with the stored physical row and arena facts, then suffice to construct the complete dual-fringe compiler input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_f4.hex_f3.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedEmptyContextInput
import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter

namespace DynApproxIdx.Main.NativeGoodCanonicalEmptyParseInput
open NativeGoodCanonicalPreparedEmptyContextInput NativeGoodCanonicalPreparedPatchInput
open NativeGoodCanonicalEditStartPrepared NativeParseLevelsNoLetter NativeParseLevels
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeLetterIngress NativePatchRelay NativeEditFringes DualPatchFringes
open FixedScaleController (PassRow rowAddress)
open OrderedNameTable SignatureArena PreparedParseContexts
open RangeTree.RAM

/-- Construct the first empty-row compiler input directly from a sound no-letter parse image,
the canonical prepared edit, and its relocated physical windows. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (ts : List ℕ) (L : List ParseSymbol)
    (parseNames : ℕ → ParseSymbol → ℕ) (e : NativeLetterIngress.Edit)
    (i bo bn : ℕ) (u d : NatState) (L' : List ParseSymbol),
    NativeGoodCanonicalEditStartPrepared.WindowResult ops ts L parseNames e i bo bn u d L' →
    ∀ (arenas : Pass → Arena) (D H top U : ℕ)
      (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      ImageWithNoLetter ops arenas D H top U rows xs dones decs names d →
      0 < H → xs 0 = none →
      let a := arenaAt ops arenas 0
      let row := rows 0
      let done := doneAt ops dones 0
      ∀ (before after : List ℕ),
        before = List.replicate e.oldLength (u.mem 56) →
        after = List.replicate e.newLength (u.mem 56) →
        windowData U row D 0 H i before.length after.length bo bn d.mem →
        i < a.R → before.length < a.R → after.length < a.R →
        Band a.R bo before → Band a.R bn after →
        scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
        (∀ z, active bo before.length z → ¬active bn after.length z) →
        DualPatchFringes.Input (ops 0) a D 0 H top U row none done
          (decs 0) (names 0) i bo bn before after (spelling L') (fun _ => false) d

end DynApproxIdx.Main.NativeGoodCanonicalEmptyParseInput


