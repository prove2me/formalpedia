-- Prove2me | Definitions.hex_a6.hex_11.Def_DynApproxIdx_Main_NativeGoodEmptyFirstPreparedBuffersTotalBound
-- name    : DynApproxIdx_Main_NativeGoodEmptyFirstPreparedBuffersTotalBound
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T17:24:24.379213+00:00
-- url     : https://prove2.me/theorems/a6115bd8-c513-56dd-9cba-546db89bc1a5
-- title:
--   Compose the complete first-insertion buffer setup run
-- statement:
--   Starting from the raw state after prepared scalar ingress, the program that installs distinct old/new window pointers, restores the parse-arena header, and prepares the dual-fringe patch buffers completes in at most 182 word-RAM steps. Its final state carries the saved origin and both context spans.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_0d.hex_65.Def_DynApproxIdx_Main_NativeGoodEmptyFirstEditParseImage
import Definitions.hex_f1.hex_b4.Def_DynApproxIdx_Main_NativeGoodEmptyCanonicalWindow
import Definitions.hex_9e.hex_47.Def_DynApproxIdx_Main_NativeGoodEmptyCompilerModeInput
import Definitions.hex_e9.hex_7e.Def_DynApproxIdx_Main_NativePrepareEditPatchBuffers
import Definitions.hex_20.hex_19.Def_DynApproxIdx_Main_NativeEditLayerOriginFit

namespace DynApproxIdx.Main.NativeGoodEmptyFirstPreparedBuffersTotalBound
open NativeGoodEmptyFirstEditParseImage NativeGoodEmptyCanonicalWindow
open NativeGoodEmptyCompilerModeInput NativeGoodCanonicalEditStartPrepared
open NativeParseLevelsNoLetter NativeParseLevels NativeParseLevelsInit
open NativeGoodTextImage NativeStartEditDirectory NativeGoodEditIngressProgram
open NativeGoodEmptyLiveSeed NativeEnterRejectedMode NativeLetterIngress
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativePatchRelay DualPatchFringes
open FixedScaleController (PassRow header)
open OrderedNameTable RangeTree.RAM

/-- From the initialized empty parse image, prepare the first dual-fringe patch buffers and save
the parse origin; the setup and preparation together take at most 182 steps. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H parseU : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodTextImage.Image w sc M X E N C D H parseU ops arenas [] [] coins m →
    ∀ (R B jobs parseTop : ℕ) (rows : ℕ → PassRow)
      (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
      (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
      (parseNames : ℕ → ParseSymbol → ℕ) (initial : NatState)
      (high : ∀ mo, highReady (minSource D H) (dones mo))
      (fallbackU inv top i : ℕ) (e : Edit) (s0 raw final : NatState)
      (words : ℕ) (L' : List ParseSymbol),
      ImageWithNoLetter ops arenas D H parseTop parseU rows xs dones decs names initial →
      xs 0 = none →
      160 ≤ parseU → arenas = NativeParseLevelsInit.arenas R B jobs parseU H →
      66 * parseU + 32 ≤ top → parseU + 1 ≤ fallbackU →
      66 * parseU + 32 ≤ inv → 0 < H →
      BEval R (NativeGoodEditIngressProgram.program fallbackU inv)
        (((NativeGoodEmptyLiveSeed.seed fallbackU inv B top
          (initial.put (header + 7) fallbackU)).put DualPatchFringes.oldMiddle
            (NativeEnterRejectedMode.middle fallbackU)).put DualPatchFringes.newMiddle
              (NativeEnterRejectedMode.middle fallbackU)) 5 s0 →
      NativeStartEditDirectory.Prepared R B top (NativeEnterRejectedMode.width fallbackU)
        (NativeEnterRejectedMode.middle fallbackU) (NativeEnterRejectedMode.middle fallbackU)
        (NativeEnterRejectedMode.descriptor fallbackU) inv i none [] e [] s0 raw final words L' →
      final.mem (header + 4) = D → final.mem (header + 5) = H →
      final.mem (header + 7) = fallbackU →
      e.oldLength + e.newLength = 1 → (e.oldLength = 0 ∨ e.newLength = 0) →
      131 ≤ NativeEnterRejectedMode.middle fallbackU →
      NativeEnterRejectedMode.middle fallbackU + 13 < R →
      DualPatchFringes.scratch parseU + 67 ≤ NativeEnterRejectedMode.middle fallbackU - 3 →
      parseU < R →
      let a := NativeParseLevels.arenaAt ops arenas 0
      i < a.R → e.oldLength < a.R → e.newLength < a.R →
      NativeEnterRejectedMode.middle fallbackU + 16 < a.R →
      ∃ (bo bn : ℕ) (d' : NatState) (k : ℕ) (dOut : NatState),
        (bo = NativeEnterRejectedMode.middle fallbackU ∧
          bn = NativeEnterRejectedMode.middle fallbackU + 10 ∨
          bo = NativeEnterRejectedMode.middle fallbackU + 10 ∧
          bn = NativeEnterRejectedMode.middle fallbackU) ∧
        BEval R (Cmd.seq (NativeGoodDistinctPointerInstall.program bo bn)
          (.store (.lit (header + 7)) (.lit parseU))) final 3 d' ∧
        k ≤ 179 ∧
        BEval a.R (NativePrepareEditPatchBuffers.program (ops 0)) d' k dOut ∧
        BEval R (Cmd.seq
          (Cmd.seq (NativeGoodDistinctPointerInstall.program bo bn)
            (.store (.lit (header + 7)) (.lit parseU)))
          (NativePrepareEditPatchBuffers.program (ops 0))) final (3 + k) dOut ∧
        3 + k ≤ 182 ∧
        NativePrepareEditPatchBuffers.Result (ops 0) parseU i bo bn none (decs 0) (names 0)
          (List.replicate e.oldLength (raw.mem 56))
          (List.replicate e.newLength (raw.mem 56))
          (NativePatchRelay.spelling L') (fun _ => false) d' dOut

end DynApproxIdx.Main.NativeGoodEmptyFirstPreparedBuffersTotalBound


