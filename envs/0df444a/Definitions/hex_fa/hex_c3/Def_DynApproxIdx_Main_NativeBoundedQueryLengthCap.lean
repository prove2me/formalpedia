-- Prove2me | Definitions.hex_fa.hex_c3.Def_DynApproxIdx_Main_NativeBoundedQueryLengthCap
-- name    : DynApproxIdx_Main_NativeBoundedQueryLengthCap
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:16:55.784575+00:00
-- url     : https://prove2.me/theorems/fac3af2c-2bcb-570f-9b2d-2a19fb1ec4d8
-- title:
--   Bounded query length from the maximum encoded input word
-- statement:
--   For a query in a valid operation sequence, the query length is one of the encoded input words. Therefore it is at most the sequence maximum word, and whenever the fixed-scale parameter includes that maximum word, the query length is strictly below the fixed-scale RAM capacity.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Theorem 1.1 word-RAM input convention.

import Definitions.hex_6b.hex_a1.Def_DynApproxIdx_Main_NativeFallbackFitsBounded

namespace DynApproxIdx.Main.NativeBoundedQueryLengthCap
open NativeFallbackFitsBounded (Fits)

/-- The encoded query length is bounded by the sequence's maximum input word, hence by a
fallback scale that includes `maxWord`. -/
def Spec : Prop :=
  ∀ (sc w M N k : ℕ) (σ : List Op) (i : ℕ) (κ : QKind) (P : List ℕ),
    Fits sc w M N k σ i (.qry κ P) → maxWord σ ≤ sc → P.length < RangeTree.RAM.cap sc
end DynApproxIdx.Main.NativeBoundedQueryLengthCap


