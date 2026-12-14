-- Prove2me | Definitions.hex_ac.hex_aa.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafeFromReady
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafeFromReady
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T23:24:06.143653+00:00
-- url     : https://prove2.me/theorems/acaac953-bbfa-569c-b9e6-8f10d9d9449c
-- title:
--   Safe bounded query input from a ready fallback image
-- statement:
--   A ready rejected-query image and a bounded query input together provide the framed RAM input required by the safe short fallback query. The query’s snapshot callback is transported only across states that preserve the high memory outside the pattern buffer.
-- source:
--   Dynamic Approximate Text Indexing, Section 9, rejected-query fallback construction.

import Definitions.hex_f5.hex_ef.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafe
import Definitions.hex_ce.hex_97.Def_DynApproxIdx_Main_NativeReadyRejectedQuery

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafeFromReady
open RangeTree.RAM SignatureArena
open NativeBoundedFallbackQueryRAMSafe (Input)
open NativeBoundedFallbackQueryInput (Input)
open NativeReadyRejectedQuery (Input)
open NativeEnterRejectedMode (pattern snapshot scratch)

def Spec : Prop :=
  ∀ (R U B top inv root k frame : ℕ) (x : Option Bin) (names : List ParseSymbol)
    (P T tail : List ℕ) (κ : QKind) (s : NatState),
    NativeReadyRejectedQuery.Input R U B top inv root k x names P T tail κ s →
    NativeBoundedFallbackQueryInput.Input R frame (pattern U inv) (snapshot U inv) (scratch U inv)
      root inv k T.length κ P tail s →
    NativeBoundedFallbackQueryRAMSafe.Input R frame B top root inv (pattern U inv) (snapshot U inv)
      (scratch U inv) k x names P T tail κ s
end DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafeFromReady


