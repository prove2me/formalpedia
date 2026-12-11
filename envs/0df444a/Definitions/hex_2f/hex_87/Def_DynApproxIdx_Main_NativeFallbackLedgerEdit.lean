-- Prove2me | Definitions.hex_2f.hex_87.Def_DynApproxIdx_Main_NativeFallbackLedgerEdit
-- name    : DynApproxIdx_Main_NativeFallbackLedgerEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T09:24:37.892916+00:00
-- url     : https://prove2.me/theorems/2f87a175-f691-5bdf-b527-b19b0148cdab
-- title:
--   An edit in the fallback mode advances the edit-indexed fallback image
-- statement:
--   In the fallback mode of the installed fixed-scale machine, the insertion or deletion at text position p handed to the update slot runs the fallback edit, completes within the space bound, and leaves the fallback image of the edited text after one more edit.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_eb.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedger

namespace DynApproxIdx.Main.NativeFallbackLedgerEdit
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc)
open NativeAssembleCoinFixedScale (Handoff)
open NativeAssembleFixedScale (RunHandler)
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open NativeFallbackLedger (FallbackAt)
open NativeFallbackImage (Fits)
open NativeFallbackQueryOperation (machineOf hardPc)
open NativeLetterIngress (Edit)

/-- In the fallback mode, an edit handed to the update slot runs the fallback edit on the live
raw text, stays within the space, and leaves the fallback image of the edited text after one more edit for the next
operation. The operation `i` of the sequence is the edit `e` at text position `p`. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program) (k : ℕ) (σ : List Op) (w sc M X E N C : ℕ)
    (image : Image w) (η : ℕ→BitVec w) (good : Prop) (space budget : ℝ) (i p : ℕ) (e : Edit)
    (v u : Config w),
    let next:=startPc levels power
    let T:=textAt σ i
    Fits sc w M N k σ i (e.operation p) → ¬good →
    (∀ es ts coins m,FallbackAt sc M X E N C es.length ts m → image es ts coins m) →
    ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space →
    Invariant image σ k next i v → FallbackAt sc M X E N C (editHistory σ i).length T v.mem →
    Handoff next (endPc next) (hardPc levels power goodEdit) k i (e.operation p) T space v u →
    RunHandler (machineOf levels power goodEdit goodQuery) η (Invariant image σ k next) i k T (e.operation p) space budget good u
end DynApproxIdx.Main.NativeFallbackLedgerEdit


