-- Prove2me | Definitions.hex_9e.hex_47.Def_DynApproxIdx_Main_NativeGoodEmptyCompilerModeInput
-- name    : DynApproxIdx_Main_NativeGoodEmptyCompilerModeInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T16:35:24.645685+00:00
-- url     : https://prove2.me/theorems/9e474ced-ecaa-5cd4-b599-51574a3158c1
-- title:
--   Restore parse mode and build the first empty-context compiler input
-- statement:
--   After the prepared first edit, the shared size header still names the separately sized fallback arena. Redirecting the old and new window controls and restoring the parse arena size leaves the empty parse image intact. The parse image and prepared controls then construct the first dual-fringe compiler input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_14.hex_7f.Def_DynApproxIdx_Main_NativeGoodCanonicalEditStartPrepared
import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_08.hex_e0.Def_DynApproxIdx_Main_NativeGoodDistinctPatchWindows
import Definitions.hex_87.hex_07.Def_DynApproxIdx_Main_NativeGoodDistinctPointerInstall
import Definitions.hex_f4.hex_f3.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedEmptyContextInput

namespace DynApproxIdx.Main.NativeGoodEmptyCompilerModeInput
open NativeGoodCanonicalEditStartPrepared NativeParseLevelsNoLetter NativeParseLevels
open NativeGoodDistinctPatchWindows NativeGoodDistinctPointerInstall
open NativeGoodCanonicalPreparedEmptyContextInput NativeGoodCanonicalPreparedPatchInput
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeLetterIngress NativePatchRelay NativeEditFringes DualPatchFringes NativeStartEditDirectory
open FixedScaleController (PassRow rowAddress)
open OrderedNameTable SignatureArena PreparedParseContexts RangeTree.RAM

/-- After raw fallback preparation, redirect the two edit-window controls and restore the
parse-arena size header. The empty parse image then provides the first repair compiler input. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (parseNames : ℕ → ParseSymbol → ℕ)
    (e : NativeLetterIngress.Edit) (i mid : ℕ) (u d : NatState) (L' : List ParseSymbol),
    NativeGoodCanonicalEditStartPrepared.WindowResult ops [] [] parseNames e i mid mid u d L' →
    ∀ (R B top wb rawRow rb : ℕ) (T : List ℕ) (s : NatState) (words : ℕ),
      NativeStartEditDirectory.Prepared R B top wb mid mid rawRow rb i none [] e T s u d words L' →
    ∀ (arenas : Pass → Arena) (D H parseTop U fallbackU : ℕ)
      (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names d →
      (∀ mo, highReady (minSource D H) (dones mo)) →
      0 < H → xs 0 = none → 160 ≤ U → U < R →
      d.mem (FixedScaleController.header + 4) = D →
      d.mem (FixedScaleController.header + 5) = H →
      d.mem (FixedScaleController.header + 7) = fallbackU →
      e.oldLength + e.newLength = 1 → (e.oldLength = 0 ∨ e.newLength = 0) →
      131 ≤ mid → mid + 13 < R → scratch U + 67 ≤ mid - 3 →
      let a := arenaAt ops arenas 0
      i < a.R → e.oldLength < a.R → e.newLength < a.R → mid + 16 < a.R →
      ∃ (bo bn : ℕ) (d' : NatState),
        (bo = mid ∧ bn = mid + 10 ∨ bo = mid + 10 ∧ bn = mid) ∧
        BEval R (Cmd.seq (NativeGoodDistinctPointerInstall.program bo bn)
          (.store (.lit (FixedScaleController.header + 7)) (.lit U))) d 3 d' ∧
        DualPatchFringes.Input (ops 0) a D 0 H parseTop U (rows 0) none
          (doneAt ops dones 0) (decs 0) (names 0) i bo bn
          (List.replicate e.oldLength (u.mem 56))
          (List.replicate e.newLength (u.mem 56))
          (spelling L') (fun _ => false) d'

end DynApproxIdx.Main.NativeGoodEmptyCompilerModeInput


