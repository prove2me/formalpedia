-- Prove2me | Definitions.hex_f9.hex_19.Def_DynApproxIdx_Main_NativeGoodEmptyFirstExecutionImage
-- name    : DynApproxIdx_Main_NativeGoodEmptyFirstExecutionImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T19:04:26.246386+00:00
-- url     : https://prove2.me/theorems/f919ad57-b0ac-525f-a88b-43647918f77e
-- title:
--   First-insertion fringe execution with persistent parse image
-- statement:
--   For an insertion into the initially empty text, the native handler installs disjoint old and new windows, executes the bounded dual-fringe repair, and leaves the initialized parse directory and companion records intact. The result includes the actual execution and the preserved no-letter parse image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_0d.hex_65.Def_DynApproxIdx_Main_NativeGoodEmptyFirstEditParseImage
import Definitions.hex_f1.hex_b4.Def_DynApproxIdx_Main_NativeGoodEmptyCanonicalWindow
import Definitions.hex_08.hex_e0.Def_DynApproxIdx_Main_NativeGoodDistinctPatchWindows
import Definitions.hex_87.hex_07.Def_DynApproxIdx_Main_NativeGoodDistinctPointerInstall
import Definitions.hex_1e.hex_14.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchExecution
import Definitions.hex_f4.hex_f3.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedEmptyContextInput
import Definitions.hex_31.hex_01.Def_DynApproxIdx_Main_NativeGoodEmptyContextEdges
import Definitions.hex_80.hex_f0.Def_DynApproxIdx_Main_NativeGoodEmptyFirstExecution

namespace DynApproxIdx.Main.NativeGoodEmptyFirstExecutionImage
open NativeGoodEmptyFirstEditParseImage NativeGoodEmptyCanonicalWindow
open NativeGoodCanonicalEditStartPrepared NativeParseLevelsNoLetter NativeParseLevels
open NativeParseLevelsInit NativeGoodTextImage NativeStartEditDirectory
open NativeGoodDistinctPatchWindows NativeGoodDistinctPointerInstall
open NativeGoodCanonicalPreparedPatchExecution NativeGoodCanonicalPreparedPatchInput
open NativeGoodEmptyContextEdges
open NativeGoodEmptyLiveSeed NativeEnterRejectedMode NativeLetterIngress
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativePatchRelay NativeEditFringes DualPatchFringes
open FixedScaleController (PassRow header)
open OrderedNameTable SignatureArena PreparedParseContexts RangeTree.RAM

structure OutputWitness (op : FragmentPass) (U i bo bn : ℕ)
    (x : OrderedNameTable.Table) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (before after : List ℕ) (width : ℕ → ℕ) (side : ℕ → Bool) (s d : NatState) : Type where
  output : DualPatchFringes.Output op U i bo bn x dec name before after width side s d

/-- Initialize and prepare the first insertion, restore parse mode, redirect its windows, and
execute the bounded dual-fringe repair program on the empty level-zero row. -/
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
      xs 0 = none → 160 ≤ parseU → arenas = NativeParseLevelsInit.arenas R B jobs parseU H →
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
      NativeEnterRejectedMode.middle fallbackU + 16 < a.R → a.R = R →
      ∃ (bo bn : ℕ) (dH dP dOut : NatState) (k : ℕ),
        (bo = NativeEnterRejectedMode.middle fallbackU ∧
          bn = NativeEnterRejectedMode.middle fallbackU + 10 ∨
          bo = NativeEnterRejectedMode.middle fallbackU + 10 ∧
          bn = NativeEnterRejectedMode.middle fallbackU) ∧
        BEval R (.store (.lit (header + 7)) (.lit parseU)) final 1 dH ∧
        BEval R (NativeGoodDistinctPointerInstall.program bo bn) dH 2 dP ∧
        NativeGoodCanonicalEditStartPrepared.WindowResult ops [] [] parseNames e i bo bn raw dP L' ∧
        k ≤ 96 * (NativeEditFringes.levels (form (none : Table)) + 1) + 82 ∧
        BEval a.R (DualPatchFringes.program (NativeParseInfo.kind (ops 0))) dP k dOut ∧
        ∃ hOutput : OutputWitness (ops 0) parseU i bo bn none (decs 0) (names 0)
          (List.replicate e.oldLength (raw.mem 56))
          (List.replicate e.newLength (raw.mem 56))
          (spelling L') (fun _ => false) dP dOut,
          ImageWithNoLetter ops arenas D H parseTop parseU rows xs dones decs names dOut

end DynApproxIdx.Main.NativeGoodEmptyFirstExecutionImage


