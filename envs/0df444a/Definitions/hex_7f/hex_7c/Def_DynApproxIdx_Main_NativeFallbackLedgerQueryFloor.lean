-- Prove2me | Definitions.hex_7f.hex_7c.Def_DynApproxIdx_Main_NativeFallbackLedgerQueryFloor
-- name    : DynApproxIdx_Main_NativeFallbackLedgerQueryFloor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T20:50:17.695968+00:00
-- url     : https://prove2.me/theorems/7f7cfd66-cb9d-5214-abe2-4ebb2764aacc
-- title:
--   Fallback query preservation with a cursor floor
-- statement:
--   A residual exact query preserves the fallback ledger of the current text, including a reserved lower bound on its heap cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Section 9.

import Definitions.hex_72.hex_24.Def_DynApproxIdx_Main_NativeFallbackLedgerEditFloor

namespace DynApproxIdx.Main.NativeFallbackLedgerQueryFloor
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc)
open NativeAssembleCoinFixedScale (Handoff)
open NativeAssembleFixedScale (RunHandler)
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open NativeFallbackImage (Fits)
open NativeFallbackLedgerEditFloor (FallbackAtFloor)
open NativeFallbackQueryOperation (machineOf hardPc)

/-- A residual exact query preserves a fallback ledger and its heap-cursor floor. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program) (k : ℕ) (σ : List Op)
    (w sc M X E N C floor : ℕ) (image : Image w) (η : ℕ→BitVec w) (good : Prop)
    (space budget : ℝ) (i : ℕ) (κ : QKind) (P : List ℕ) (v u : Config w),
    let next := startPc levels power
    let T := textAt σ i
    Fits sc w M N k σ i (.qry κ P) → directCount k T.length P.length κ = none → ¬good →
    (∀ es ts coins m, FallbackAtFloor floor sc M X E N C es.length ts m → image es ts coins m) →
    ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space →
    Invariant image σ k next i v →
    FallbackAtFloor floor sc M X E N C (editHistory σ i).length T v.mem →
    Handoff next (endPc next) (hardPc levels power goodEdit) k i (.qry κ P) T space v u →
    RunHandler (machineOf levels power goodEdit goodQuery) η
      (Invariant image σ k next) i k T (.qry κ P) space budget good u
end DynApproxIdx.Main.NativeFallbackLedgerQueryFloor


