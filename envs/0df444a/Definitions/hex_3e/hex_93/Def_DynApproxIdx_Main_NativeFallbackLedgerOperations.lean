-- Prove2me | Definitions.hex_3e.hex_93.Def_DynApproxIdx_Main_NativeFallbackLedgerOperations
-- name    : DynApproxIdx_Main_NativeFallbackLedgerOperations
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T09:30:26.705614+00:00
-- url     : https://prove2.me/theorems/3e9389db-dfb8-5d1a-934a-f6541ba7079c
-- title:
--   The operation contract of the installed machine in the fallback mode
-- statement:
--   In the fallback mode of the installed fixed-scale machine, with the fallback image indexed by the number of edits, for every operation of the sequence the dispatcher has room, edits and residual queries run correctly within the space, and every image containing the edit-indexed fallback image is kept for the next operation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_2f.hex_87.Def_DynApproxIdx_Main_NativeFallbackLedgerEdit
import Definitions.hex_86.hex_ca.Def_DynApproxIdx_Main_NativeFallbackLedgerQuery

namespace DynApproxIdx.Main.NativeFallbackLedgerOperations
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc overhead)
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open NativeFallbackLedger (FallbackAt)
open NativeFixedScaleHandlers (Operations)
open NativeFallbackImage (Fits)
open NativeFallbackQueryOperation (machineOf hardPc)

/-- In the fallback mode, every operation of the sequence meets the leaf's operation contract:
the dispatcher has room, and the edit and residual query handlers of the installed machine run
correctly within the space and keep any image that contains the edit-indexed fallback image. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program) (k : ℕ) (σ : List Op) (w sc M X E N C : ℕ)
    (image : Image w) (η : ℕ→BitVec w) (good : Prop) (space budget : ℝ) (i : ℕ) (o : Op) (v : Config w),
    let next:=startPc levels power
    let T:=textAt σ i
    Fits sc w M N k σ i o → ¬good →
    (∀ es ts coins m,FallbackAt sc M X E N C es.length ts m → image es ts coins m) →
    ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space → overhead ≤ C →
    Invariant image σ k next i v → FallbackAt sc M X E N C (editHistory σ i).length T v.mem →
    Operations (machineOf levels power goodEdit goodQuery) η (Invariant image σ k next) next (endPc next)
      (hardPc levels power goodEdit) k i o T space budget good v
end DynApproxIdx.Main.NativeFallbackLedgerOperations


