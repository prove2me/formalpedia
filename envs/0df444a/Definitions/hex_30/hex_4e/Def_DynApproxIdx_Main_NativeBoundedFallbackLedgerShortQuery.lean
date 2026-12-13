-- Prove2me | Definitions.hex_30.hex_4e.Def_DynApproxIdx_Main_NativeBoundedFallbackLedgerShortQuery
-- name    : DynApproxIdx_Main_NativeBoundedFallbackLedgerShortQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T18:01:44.813859+00:00
-- url     : https://prove2.me/theorems/304e4c4c-292b-5c47-8811-faa8b7dee87d
-- title:
--   The existing fallback operation handler handles every short bounded query
-- statement:
--   In fallback mode, a query under the text-dependent cutoff satisfies the established stored-pattern fit contract, so the existing operation-level snapshot handler proves answer correctness, heap-space bounds, and preservation of the live fallback image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_86.hex_ca.Def_DynApproxIdx_Main_NativeFallbackLedgerQuery
import Definitions.hex_6b.hex_a1.Def_DynApproxIdx_Main_NativeFallbackFitsBounded
import Definitions.hex_93.hex_b7.Def_DynApproxIdx_Main_NativeFallbackImage
import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput

namespace DynApproxIdx.Main.NativeBoundedFallbackLedgerShortQuery
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc)
open NativeAssembleCoinFixedScale (Handoff)
open NativeAssembleFixedScale (RunHandler)
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open NativeFallbackLedger (FallbackAt)
open NativeFallbackQueryOperation (machineOf hardPc)

/-- The established operation-level snapshot fallback applies to a bounded-fit query whenever
the query lies under the text-dependent cutoff. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program) (k : ℕ) (σ : List Op)
    (w sc M X E N C : ℕ) (image : Image w) (η : ℕ→BitVec w) (good : Prop)
    (space budget : ℝ) (i : ℕ) (κ : QKind) (P : List ℕ) (v u : Config w),
    NativeFallbackFitsBounded.Fits sc w M N k σ i (.qry κ P) →
    P.length≤NativeBoundedFallbackQueryInput.cutoff κ (textAt σ i).length k →
    directCount k (textAt σ i).length P.length κ=none → ¬good →
    (∀ es ts coins m,FallbackAt sc M X E N C es.length ts m → image es ts coins m) →
    ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space →
    Invariant image σ k (startPc levels power) i v →
    FallbackAt sc M X E N C (editHistory σ i).length (textAt σ i) v.mem →
    Handoff (startPc levels power) (endPc (startPc levels power))
      (hardPc levels power goodEdit) k i (.qry κ P) (textAt σ i) space v u →
    RunHandler (machineOf levels power goodEdit goodQuery) η
      (Invariant image σ k (startPc levels power)) i k (textAt σ i) (.qry κ P) space budget good u
end DynApproxIdx.Main.NativeBoundedFallbackLedgerShortQuery


