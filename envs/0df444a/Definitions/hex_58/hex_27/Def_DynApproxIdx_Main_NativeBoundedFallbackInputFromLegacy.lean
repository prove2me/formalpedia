-- Prove2me | Definitions.hex_58.hex_27.Def_DynApproxIdx_Main_NativeBoundedFallbackInputFromLegacy
-- name    : DynApproxIdx_Main_NativeBoundedFallbackInputFromLegacy
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T17:44:49.451403+00:00
-- url     : https://prove2.me/theorems/58271a8c-c2f3-591e-97bc-bf553f115907
-- title:
--   Legacy fallback frames satisfy bounded query ingress on the short branch
-- statement:
--   If a fallback query fits the text-dependent cutoff, its established query-frame input yields all premises required by the bounded streaming ingress, provided the reserved cutoff window fits in memory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_0d.hex_2b.Def_DynApproxIdx_Main_NativeFallbackQueryInput
import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput

namespace DynApproxIdx.Main.NativeBoundedFallbackInputFromLegacy
open NativeFallbackQueryInput (Input)
open NativeBoundedFallbackQueryInput (cutoff)

/-- A legacy decoded fallback frame supplies the bounded reader on its short-pattern branch.
The explicit range premise reserves the full text-dependent cutoff window. -/
def Spec : Prop :=
  ∀ (R frame a b tmp root inv k n : ℕ) (κ : QKind) (P tail : List ℕ) (s : RangeTree.RAM.NatState),
    Input R frame a b tmp root inv k n κ P tail s →
    P.length≤cutoff κ n k →
    a+cutoff κ n k<R → cutoff κ n k<R →
    NativeBoundedFallbackQueryInput.Input R frame a b tmp root inv k n κ P tail s
end DynApproxIdx.Main.NativeBoundedFallbackInputFromLegacy


