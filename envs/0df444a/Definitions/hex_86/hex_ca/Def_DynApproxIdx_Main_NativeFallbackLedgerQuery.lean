-- Prove2me | Definitions.hex_86.hex_ca.Def_DynApproxIdx_Main_NativeFallbackLedgerQuery
-- name    : DynApproxIdx_Main_NativeFallbackLedgerQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T09:20:58.216663+00:00
-- url     : https://prove2.me/theorems/86ca7193-440c-57e2-85ef-7e5e15de6f61
-- title:
--   A residual query in the fallback mode keeps the edit-indexed fallback image
-- statement:
--   In the fallback mode of the installed fixed-scale machine, a residual query handed to the query slot runs the exact fallback, completes with a correct answer within the space bound, and leaves the fallback image after the same number of edits for the next operation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_eb.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedger

namespace DynApproxIdx.Main.NativeFallbackLedgerQuery
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc)
open NativeAssembleCoinFixedScale (Handoff)
open NativeAssembleFixedScale (RunHandler)
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open NativeFallbackImage (Fits)
open NativeFallbackLedger (FallbackAt)
open NativeFallbackQueryOperation (machineOf hardPc)

/-- In the fallback mode, a residual query handed to the query slot runs the exact fallback,
answers correctly, stays within the space, and leaves the fallback image of the same text after the same number of edits for
the next operation. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program) (k : ℕ) (σ : List Op) (w sc M X E N C : ℕ)
    (image : Image w) (η : ℕ→BitVec w) (good : Prop) (space budget : ℝ) (i : ℕ) (κ : QKind) (P : List ℕ)
    (v u : Config w),
    let next:=startPc levels power
    let T:=textAt σ i
    Fits sc w M N k σ i (.qry κ P) → directCount k T.length P.length κ=none → ¬good →
    (∀ es ts coins m,FallbackAt sc M X E N C es.length ts m → image es ts coins m) →
    ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space →
    Invariant image σ k next i v → FallbackAt sc M X E N C (editHistory σ i).length T v.mem →
    Handoff next (endPc next) (hardPc levels power goodEdit) k i (.qry κ P) T space v u →
    RunHandler (machineOf levels power goodEdit goodQuery) η (Invariant image σ k next) i k T (.qry κ P) space budget good u
end DynApproxIdx.Main.NativeFallbackLedgerQuery


