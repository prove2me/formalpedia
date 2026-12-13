-- Prove2me | Definitions.hex_09.hex_a3.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryCapacity
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryCapacity
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T17:41:10.657256+00:00
-- url     : https://prove2.me/theorems/09a385fe-7ddc-5ba6-a479-b0ccff82beca
-- title:
--   The streaming decoder's query length fits its word-sized counter
-- statement:
--   For every valid operation sequence and admissible word width, a query pattern's length fits the machine's numeric capacity, even though its words may be drained without storing the whole pattern.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_00.hex_9b.Def_DynApproxIdx_Main_NativeFallbackFits

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryCapacity
open NativeFallbackFits (fallbackWidth)
open RangeTree.RAM (cap)

/-- The streaming decoder's counter can represent the incoming pattern length even though the
pattern itself is not copied into the bounded text buffer. -/
def Spec : Prop :=
  ∀ (k s : ℕ) (σ : List Op) (w d : ℕ), 1 ≤ k → RestrictedSeq k s σ →
    fallbackWidth ≤ d →
    d*Nat.clog 2 (s+maxLen k σ+maxWord σ+3) ≤ w →
    ∀ (i : ℕ) (o : Op), σ[i]?=some o →
      ∀ (κ : QKind) (P : List ℕ), o=Op.qry κ P →
        P.length < cap (s+maxLen k σ+maxWord σ)
end DynApproxIdx.Main.NativeBoundedFallbackQueryCapacity


