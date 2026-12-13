-- Prove2me | Definitions.hex_6b.hex_a1.Def_DynApproxIdx_Main_NativeFallbackFitsBounded
-- name    : DynApproxIdx_Main_NativeFallbackFitsBounded
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T15:19:44.823087+00:00
-- url     : https://prove2.me/theorems/6ba18705-591d-5c85-96d4-a7614cff7cd2
-- title:
--   Fallback operation contracts with bounded pattern storage
-- statement:
--   This contract keeps the fallback word universe large enough for every numeric symbol, while bounding its text and pattern buffers using the largest text length and k. It requires a query pattern to fit the pattern buffer only when its length is at most the text length plus k; larger patterns are handled by a separate no-match streaming branch.
-- source:
--   A bounded-storage repair of the fallback interface used in §3.2 and Appendix A of Dynamic Approximate Text Indexing.

import Definitions.hex_00.hex_9b.Def_DynApproxIdx_Main_NativeFallbackFits

namespace DynApproxIdx.Main.NativeFallbackFitsBounded
open NativeFallbackFits (fallbackWidth)
open DynApproxIdx.Main.RangeTree.RAM (cap)

/-- The fallback metadata needed for every operation, with storage required only when the query
pattern is short enough that it could have a k-edit occurrence. This leaves an oversized pattern
on the input stream instead of requiring a pattern-sized heap window. -/
structure Fits (sc w M N k : ℕ) (σ : List Op) (i : ℕ) (o : Op) : Prop where
  index : σ[i]?=some o ∧ i < N ∧ N+1 < cap sc
  valid : o.Valid (textAt σ i)
  lengths : (textAt σ i).length < M ∧ (textAt σ (i+1)).length < M ∧
    (textAt σ (i+1)).length+1 < cap sc
  letters : ∀a∈textAt σ (i+1),a ≤ sc
  query : ∀κ P,o=.qry κ P → (∀j∈P,j < cap sc) ∧
    NativeApproximatePath.paths (ShortWindow.canEdit κ) k < cap sc ∧
    (P.length ≤ (textAt σ i).length+k → P.length < M)
  threshold : k < cap sc ∧ 3 ≤ sc
  width : NativeCommitRejectedEdit.Width sc w ∧ 0 < w ∧
    8*((NativeFallbackGate.loadFlag NativeRejectedHardQuery.flagCell).degree+1)*Nat.clog 2 (sc+3)≤w ∧
    NativeRejectedHardQuery.Width sc w NativeFallbackEditFrame.base

/-- Every restricted operation satisfies the bounded-buffer fallback interface. `sc` still
covers numeric symbol values; `M` is based on text length and k only. -/
def Spec : Prop :=
  ∀ (k s : ℕ) (σ : List Op) (w d : ℕ),1 ≤ k → RestrictedSeq k s σ → fallbackWidth ≤ d →
    d*Nat.clog 2 (s+maxLen k σ+maxWord σ+3) ≤ w →
    ∀ i o,σ[i]?=some o → Fits (s+maxLen k σ+maxWord σ) w (maxLen k σ+k+1) σ.length k σ i o
end DynApproxIdx.Main.NativeFallbackFitsBounded


