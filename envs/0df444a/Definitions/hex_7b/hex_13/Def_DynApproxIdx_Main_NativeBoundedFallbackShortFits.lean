-- Prove2me | Definitions.hex_7b.hex_13.Def_DynApproxIdx_Main_NativeBoundedFallbackShortFits
-- name    : DynApproxIdx_Main_NativeBoundedFallbackShortFits
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T17:58:36.254412+00:00
-- url     : https://prove2.me/theorems/7b132f35-63c6-56ad-be71-edd461c0636a
-- title:
--   Short bounded queries satisfy the existing fallback storage contract
-- statement:
--   A query pattern at or below its Hamming or edit-distance occurrence cutoff necessarily fits in the bounded fallback buffer, so the existing snapshot query handler contract applies.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6b.hex_a1.Def_DynApproxIdx_Main_NativeFallbackFitsBounded
import Definitions.hex_93.hex_b7.Def_DynApproxIdx_Main_NativeFallbackImage
import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput

namespace DynApproxIdx.Main.NativeBoundedFallbackShortFits
open NativeBoundedFallbackQueryInput (cutoff)

/-- A query under the text-dependent cutoff satisfies the legacy stored-pattern fit contract.
Thus the established snapshot handler applies on the short branch with the bounded text buffer. -/
def Spec : Prop :=
  ∀ (sc w M N k : ℕ) (σ : List Op) (i : ℕ) (o : Op),
    NativeFallbackFitsBounded.Fits sc w M N k σ i o →
    ∀ (κ : QKind) (P : List ℕ), o=Op.qry κ P →
      P.length≤cutoff κ (textAt σ i).length k →
      NativeFallbackImage.Fits sc w M N k σ i o
end DynApproxIdx.Main.NativeBoundedFallbackShortFits


