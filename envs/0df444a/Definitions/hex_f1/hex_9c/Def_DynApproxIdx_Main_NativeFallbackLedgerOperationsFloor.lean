-- Prove2me | Definitions.hex_f1.hex_9c.Def_DynApproxIdx_Main_NativeFallbackLedgerOperationsFloor
-- name    : DynApproxIdx_Main_NativeFallbackLedgerOperationsFloor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T20:51:54.531527+00:00
-- url     : https://prove2.me/theorems/f19c6acd-54b8-54b7-9b3b-a83963684b7e
-- title:
--   Fallback operation handlers with a cursor floor
-- statement:
--   For every fallback edit or residual query, the installed machine satisfies the operation contract while preserving the fallback ledger and its reserved heap-cursor floor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Section 9.

import Definitions.hex_72.hex_24.Def_DynApproxIdx_Main_NativeFallbackLedgerEditFloor
import Definitions.hex_7f.hex_7c.Def_DynApproxIdx_Main_NativeFallbackLedgerQueryFloor

namespace DynApproxIdx.Main.NativeFallbackLedgerOperationsFloor
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc overhead)
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open NativeFallbackLedgerEditFloor (FallbackAtFloor)
open NativeFixedScaleHandlers (Operations)
open NativeFallbackImage (Fits)
open NativeFallbackQueryOperation (machineOf hardPc)

/-- Every fallback operation preserves the ledger and its reserved cursor floor. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program) (k : ℕ) (σ : List Op) (w sc M X E N C floor : ℕ)
    (image : Image w) (η : ℕ→BitVec w) (good : Prop) (space budget : ℝ) (i : ℕ) (o : Op) (v : Config w),
    let next := startPc levels power
    let T := textAt σ i
    Fits sc w M N k σ i o → ¬good →
    (∀ es ts coins m, FallbackAtFloor floor sc M X E N C es.length ts m → image es ts coins m) →
    ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space → overhead ≤ C →
    Invariant image σ k next i v →
    FallbackAtFloor floor sc M X E N C (editHistory σ i).length T v.mem →
    Operations (machineOf levels power goodEdit goodQuery) η (Invariant image σ k next) next (endPc next)
      (hardPc levels power goodEdit) k i o T space budget good v
end DynApproxIdx.Main.NativeFallbackLedgerOperationsFloor


