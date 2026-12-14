-- Prove2me | Definitions.hex_ef.hex_d0.Def_DynApproxIdx_Main_NativeReadyRejectedQueryFromLive
-- name    : DynApproxIdx_Main_NativeReadyRejectedQueryFromLive
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T23:32:32.605834+00:00
-- url     : https://prove2.me/theorems/efd04bc9-24cf-5332-a6e2-3528a048d232
-- title:
--   Prepare a rejected query directly from the live fallback image
-- statement:
--   A live fallback image together with the rejected query header and a high-memory frame supplies the exact raw query state required by the fallback parser. The tree and inverse map remain valid because only the low control frame and pattern buffer may change.
-- source:
--   Dynamic Approximate Text Indexing, Section 9, raw fallback index.

import Definitions.hex_03.hex_82.Def_DynApproxIdx_Main_NativeRejectedLive

namespace DynApproxIdx.Main.NativeReadyRejectedQueryFromLive
open RangeTree.RAM SignatureArena OrderedNameTable
open NativeRejectedLive (Live)
open NativeReadyRejectedQuery (Input)
open NativeEnterRejectedMode (config)
open NativeNumericFormation (wordsAt)
open NativeLetterIngress (rootAt)

def Spec : Prop :=
  ∀ (R U inv B top k : ℕ) (t : Table) (L : List ParseSymbol) (old : Table)
    (T P tail : List ℕ) (κ : QKind) (s u : NatState),
    Live R U inv B top t L old T s → top ≤ inv → T.length < U → P.length < U →
    rootAt B R top s (s.mem FixedScaleController.directory) (old.map encode) →
    k<R → NativeApproximatePath.paths (ShortWindow.canEdit κ) k<R →
    (∀j∈P,j<R) → u.input=P++tail → u.mem 0=P.length →
    u.mem 4=FixedScaleDispatch.tag (.qry κ P) → u.mem 5=T.length → u.mem 6=k →
    (∀j,128≤j → u.mem j=s.mem j) →
    Input R U B top inv (s.mem FixedScaleController.directory) k
      (old.map encode) L P T tail κ u
end DynApproxIdx.Main.NativeReadyRejectedQueryFromLive


