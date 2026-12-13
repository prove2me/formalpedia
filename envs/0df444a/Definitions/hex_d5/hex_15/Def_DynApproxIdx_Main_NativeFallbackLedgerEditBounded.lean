-- Prove2me | Definitions.hex_d5.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedgerEditBounded
-- name    : DynApproxIdx_Main_NativeFallbackLedgerEditBounded
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:00:41.199965+00:00
-- url     : https://prove2.me/theorems/d51517e8-d113-5afc-b406-3cb08414b012
-- title:
--   Fallback edit operation in the bounded fixed-scale machine
-- statement:
--   For every rejected edit operation in a restricted sequence, the bounded fixed-scale machine executes the raw-text edit, returns to its next reader, preserves the fallback representation of the updated text, and satisfies the stated per-edit time and memory limits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3 and 9.

import Definitions.hex_eb.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedger
import Definitions.hex_61.hex_9b.Def_DynApproxIdx_Main_NativeRejectedEditHandlerBounded
import Definitions.hex_b5.hex_1e.Def_DynApproxIdx_Main_NativeGoodHandlerCoreBounded

namespace DynApproxIdx.Main.NativeFallbackLedgerEditBounded
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc)
open NativeAssembleCoinFixedScale (Handoff)
open NativeAssembleFixedScale (RunHandler)
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open NativeFallbackLedger (FallbackAt)
open NativeFallbackImage (Fits)
open NativeGoodHandlerCoreBounded (machineOf hardPc)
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
end DynApproxIdx.Main.NativeFallbackLedgerEditBounded


