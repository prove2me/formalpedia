-- Prove2me | Definitions.hex_7d.hex_0e.Def_DynApproxIdx_Main_NativeGoodEmptyCompilerInput
-- name    : DynApproxIdx_Main_NativeGoodEmptyCompilerInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T16:14:55.619833+00:00
-- url     : https://prove2.me/theorems/7d0e5dcd-6448-599e-8e51-003c9c6d95f5
-- title:
--   Construct the first dual-fringe input from the empty parse image
-- statement:
--   For a first insertion into an initially empty parse image, the prepared edit establishes the RAM control fields and the persistent image supplies the selected arena, directory row, dictionary and readiness facts. Under explicit bounds separating the two replacement buffers from the parser scratch area, these facts construct the full input for the dual-fringe compiler.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_f4.hex_f3.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedEmptyContextInput
import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter

namespace DynApproxIdx.Main.NativeGoodEmptyCompilerInput
open NativeGoodCanonicalPreparedEmptyContextInput NativeGoodCanonicalEditStartPrepared
open NativeParseLevelsNoLetter NativeParseLevels NativeStartEditDirectory
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeLetterIngress NativePatchRelay NativeEditFringes DualPatchFringes
open FixedScaleController (PassRow rowAddress)
open OrderedNameTable SignatureArena PreparedParseContexts
open RangeTree.RAM

/-- At the first insertion, the persistent empty parse image supplies the entire parse-side
layout. The prepared ingress supplies the control cells; only address fit and separation remain
as explicit hypotheses for the first dual-fringe compiler input. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (ts : List ℕ) (L : List ParseSymbol)
    (parseNames : ℕ → ParseSymbol → ℕ) (e : NativeLetterIngress.Edit)
    (i bo bn : ℕ) (u d : NatState) (L' : List ParseSymbol),
    NativeGoodCanonicalEditStartPrepared.WindowResult ops ts L parseNames e i bo bn u d L' →
    ∀ (fwR B fwTop wb rawRow rb : ℕ) (t : OrderedNameTable.Table) (T : List ℕ)
      (s : NatState) (words : ℕ),
      NativeStartEditDirectory.Prepared fwR B fwTop wb bo bn rawRow rb i t L e T s u d words L' →
    ∀ (arenas : Pass → Arena) (D H parseTop U : ℕ)
      (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names d →
      0 < H → xs 0 = none →
      d.mem (FixedScaleController.header + 4) = D →
      d.mem (FixedScaleController.header + 5) = H →
      d.mem (FixedScaleController.header + 7) = U →
      let a := arenaAt ops arenas 0
      i < a.R → e.oldLength < a.R → e.newLength < a.R →
      Band a.R bo (List.replicate e.oldLength (u.mem 56)) →
      Band a.R bn (List.replicate e.newLength (u.mem 56)) →
      scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
      (∀ z, active bo e.oldLength z → ¬active bn e.newLength z) →
      ∃ (done : Finset ℕ),
        DualPatchFringes.Input (ops 0) a D 0 H parseTop U (rows 0) none done
          (decs 0) (names 0) i bo bn
          (List.replicate e.oldLength (u.mem 56))
          (List.replicate e.newLength (u.mem 56))
          (spelling L') (fun _ => false) d

end DynApproxIdx.Main.NativeGoodEmptyCompilerInput


