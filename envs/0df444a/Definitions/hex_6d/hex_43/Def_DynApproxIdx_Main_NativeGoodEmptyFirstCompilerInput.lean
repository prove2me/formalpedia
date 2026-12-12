-- Prove2me | Definitions.hex_6d.hex_43.Def_DynApproxIdx_Main_NativeGoodEmptyFirstCompilerInput
-- name    : DynApproxIdx_Main_NativeGoodEmptyFirstCompilerInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T16:26:47.12823+00:00
-- url     : https://prove2.me/theorems/6d43cf25-34de-5229-8d76-5849ac477df9
-- title:
--   Construct the first compiler input after relocating the patch pointers
-- statement:
--   For a first edit into an empty text, the prepared ingress initially points both patch windows to a common middle buffer. When one side is empty and the other has one letter, its words can be represented at two nearby disjoint addresses. Installing those addresses leaves the parse image intact; the prepared controls and the empty image then give the full first-level dual-fringe compiler input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_14.hex_7f.Def_DynApproxIdx_Main_NativeGoodCanonicalEditStartPrepared
import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_08.hex_e0.Def_DynApproxIdx_Main_NativeGoodDistinctPatchWindows
import Definitions.hex_87.hex_07.Def_DynApproxIdx_Main_NativeGoodDistinctPointerInstall
import Definitions.hex_f4.hex_f3.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedEmptyContextInput

namespace DynApproxIdx.Main.NativeGoodEmptyFirstCompilerInput
open NativeGoodCanonicalEditStartPrepared NativeParseLevelsNoLetter NativeParseLevels
open NativeGoodDistinctPatchWindows NativeGoodDistinctPointerInstall
open NativeGoodCanonicalPreparedEmptyContextInput NativeGoodCanonicalPreparedPatchInput
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeLetterIngress NativePatchRelay NativeEditFringes DualPatchFringes NativeStartEditDirectory
open FixedScaleController (PassRow rowAddress)
open OrderedNameTable SignatureArena PreparedParseContexts
open RangeTree.RAM

/-- Complete the first empty-context compiler input from the actual prepared edit: relocate its
empty/nonempty buffers to disjoint addresses, install those addresses in the controls, and use
the persistent parse image to supply the remaining parse-side layout. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (parseNames : ℕ → ParseSymbol → ℕ)
    (e : NativeLetterIngress.Edit) (i mid : ℕ) (u d : NatState) (L' : List ParseSymbol),
    NativeGoodCanonicalEditStartPrepared.WindowResult ops [] [] parseNames e i mid mid u d L' →
    ∀ (R B top wb rawRow rb : ℕ) (T : List ℕ) (s : NatState) (words : ℕ),
      NativeStartEditDirectory.Prepared R B top wb mid mid rawRow rb i none [] e T s u d words L' →
    ∀ (arenas : Pass → Arena) (D H parseTop U : ℕ)
      (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names d →
      (∀ mo, highReady (minSource D H) (dones mo)) →
      0 < H → xs 0 = none → 160 ≤ U →
      d.mem (FixedScaleController.header + 4) = D →
      d.mem (FixedScaleController.header + 5) = H →
      d.mem (FixedScaleController.header + 7) = U →
      e.oldLength + e.newLength = 1 → (e.oldLength = 0 ∨ e.newLength = 0) →
      131 ≤ mid → mid + 13 < R → scratch U + 67 ≤ mid - 3 →
      let a := arenaAt ops arenas 0
      i < a.R → e.oldLength < a.R → e.newLength < a.R → mid + 16 < a.R →
      ∃ (bo bn : ℕ) (d' : NatState),
        (bo = mid ∧ bn = mid + 10 ∨ bo = mid + 10 ∧ bn = mid) ∧
        BEval R (NativeGoodDistinctPointerInstall.program bo bn) d 2 d' ∧
        DualPatchFringes.Input (ops 0) a D 0 H parseTop U (rows 0) none
          (doneAt ops dones 0) (decs 0) (names 0) i bo bn
          (List.replicate e.oldLength (u.mem 56))
          (List.replicate e.newLength (u.mem 56))
          (spelling L') (fun _ => false) d'

end DynApproxIdx.Main.NativeGoodEmptyFirstCompilerInput


