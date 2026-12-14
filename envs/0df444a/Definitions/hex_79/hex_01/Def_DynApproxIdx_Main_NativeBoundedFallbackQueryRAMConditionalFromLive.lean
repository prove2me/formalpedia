-- Prove2me | Definitions.hex_79.hex_01.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMConditionalFromLive
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryRAMConditionalFromLive
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T00:12:17.112717+00:00
-- url     : https://prove2.me/theorems/79014402-4580-5ff8-9d59-4dcb896533b5
-- title:
--   Live fallback input for conditional bounded query RAM
-- statement:
--   Any live raw-text fallback state supplies the bounded query reader input; when its query is within the cutoff, the same state also supplies the framed snapshot callback. Thus a single input handles both the streamed oversized route and the materialized short route.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, fallback query execution.

import Definitions.hex_03.hex_82.Def_DynApproxIdx_Main_NativeRejectedLive
import Definitions.hex_5a.hex_5c.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMConditional
import Theorems.hex_07.hex_b5.Thm_DynApproxIdx_Main_native_bounded_fallback_input_from_live
import Theorems.hex_3f.hex_ae.Thm_DynApproxIdx_Main_native_bounded_fallback_query_ram_safe_from_live

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryRAMConditionalFromLive
open RangeTree.RAM SignatureArena OrderedNameTable
open NativeRejectedLive (Live)
open NativeBoundedFallbackQueryRAMConditional (Input)
open NativeFallbackEditFrame (base)
open NativeEnterRejectedMode (pattern snapshot scratch)

def Spec : Prop :=
  ∀ (R U inv B top k : ℕ) (t : Table) (L : List ParseSymbol) (old : Table)
    (T P tail : List ℕ) (κ : QKind) (s u : NatState),
    Live R U inv B top t L old T s → top ≤ inv → T.length+k < U →
    (∀j∈P,j<R) → P.length<R → k<R → NativeApproximatePath.paths (ShortWindow.canEdit κ) k<R →
    s.mem FixedScaleController.directory<R →
    u.input=P++tail → u.mem 0=P.length →
    u.mem 4=FixedScaleDispatch.tag (.qry κ P) → u.mem 5=T.length → u.mem 6=k →
    (∀j,128≤j → u.mem j=s.mem j) →
    Input R base B top (s.mem FixedScaleController.directory) inv
      (pattern U inv) (snapshot U inv) (scratch U inv) k
      (old.map encode) L P T tail κ u
end DynApproxIdx.Main.NativeBoundedFallbackQueryRAMConditionalFromLive


