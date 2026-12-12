-- Prove2me | Definitions.hex_a4.hex_4b.Def_DynApproxIdx_Main_NativePreparedNewWindowSpanFrame
-- name    : DynApproxIdx_Main_NativePreparedNewWindowSpanFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T22:01:14.841991+00:00
-- url     : https://prove2.me/theorems/a44be9f9-1bff-59be-9018-dea760696252
-- title:
--   The old-side frame preserves the prepared new-window source span
-- statement:
--   The old patch execution leaves the new window's pointer cells and source-word cells unchanged whenever those addresses lie outside the old table allocation and old source buffer, and outside the loader and commit control cells. Thus the prepared new-window span remains valid after publishing the old side.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativePreparedNewWindowSpanFrame
open NativeExecutePatchPair NativePatchWindowLoad DualPatchFringes
open NativeNumericFormation RangeTree.RAM NativeInternedParsePass
open DynBrooks NativeRunBoundaries SignatureArena

/-- A word address protected by the frame left by old-window execution. -/
def Protected (top words start oldLast : ℕ) (i : ℕ) : Prop :=
  Outside 64 i ∧ i ∉ NativePatchWindowLoad.changed ∧ i ∉ NativeInternedParsePass.registers ∧
  (i < top ∨ top + words ≤ i) ∧ (i < start ∨ oldLast ≤ i) ∧
  i ≠ NativePatchWindowCommit.topField ∧ i ≠ NativePatchWindowCommit.rootField ∧
  i ≠ NativePatchWindowLoad.startField .old ∧ i ≠ NativePatchWindowLoad.startField .old + 1

/-- If the new window's pointer cells and source words lie in cells protected by the old-side
frame, its prepared span remains valid after old-side publication. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (top words start oldLast middle : ℕ) (w : ℕ → ℕ) (side : ℕ → Bool)
    (lower upper : Edge) (xs : List ℕ) (s d : Config bits),
    WindowFrame .old top words start oldLast s d →
    DualPatchFringes.span (SignatureArena.observe s).mem (NativePatchWindowLoad.startField .new) middle w side lower upper xs →
    Protected top words start oldLast (NativePatchWindowLoad.startField .new) →
    Protected top words start oldLast (NativePatchWindowLoad.startField .new + 1) →
    (∀ j < (NativeNumericFormation.source w side (NativeRunBoundaries.narrow lower upper xs)).length,
      Protected top words start oldLast (middle - 3 * lower.toList.length + j)) →
    DualPatchFringes.span (SignatureArena.observe d).mem (NativePatchWindowLoad.startField .new) middle w side lower upper xs

end DynApproxIdx.Main.NativePreparedNewWindowSpanFrame


