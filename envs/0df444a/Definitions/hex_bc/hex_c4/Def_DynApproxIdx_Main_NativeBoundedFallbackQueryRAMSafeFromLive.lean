-- Prove2me | Definitions.hex_bc.hex_c4.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafeFromLive
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafeFromLive
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T23:38:19.694159+00:00
-- url     : https://prove2.me/theorems/bcc43065-88be-5852-b197-3a14bb95c715
-- title:
--   Safe short query input from a live fallback image
-- statement:
--   For a live fallback text and a query no longer than the text-dependent cutoff, the bounded query reader can be combined with a ready raw snapshot to meet the framed safe RAM contract.
-- source:
--   Dynamic Approximate Text Indexing, Section 9, raw fallback query.

import Definitions.hex_03.hex_82.Def_DynApproxIdx_Main_NativeRejectedLive
import Definitions.hex_f5.hex_ef.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafe

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafeFromLive
open RangeTree.RAM SignatureArena OrderedNameTable
open NativeRejectedLive (Live)
open NativeBoundedFallbackQueryRAMSafe (Input)
open NativeFallbackEditFrame (base)
open NativeEnterRejectedMode (pattern snapshot scratch)

def Spec : Prop :=
  ∀ (R U inv B top k : ℕ) (t : Table) (L : List ParseSymbol) (old : Table)
    (T P tail : List ℕ) (κ : QKind) (s u : NatState),
    Live R U inv B top t L old T s → top ≤ inv → T.length+k < U →
    (∀j∈P,j<R) → P.length≤NativeBoundedFallbackQueryInput.cutoff κ T.length k →
    k<R → NativeApproximatePath.paths (ShortWindow.canEdit κ) k<R →
    u.input=P++tail → u.mem 0=P.length →
    u.mem 4=FixedScaleDispatch.tag (.qry κ P) → u.mem 5=T.length → u.mem 6=k →
    (∀j,128≤j → u.mem j=s.mem j) →
    Input R base B top (s.mem FixedScaleController.directory) inv
      (pattern U inv) (snapshot U inv) (scratch U inv) k
      (old.map encode) L P T tail κ u
end DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafeFromLive


