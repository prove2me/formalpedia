-- Prove2me | Definitions.hex_46.hex_07.Def_DynApproxIdx_Main_NativeBoundedFallbackInputFromLive
-- name    : DynApproxIdx_Main_NativeBoundedFallbackInputFromLive
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T18:13:00.188592+00:00
-- url     : https://prove2.me/theorems/4607eb5c-2932-5547-9b14-44b97a0f0640
-- title:
--   The live fallback image supplies bounded streamed-query input without pattern storage
-- statement:
--   A residual query header on the live raw-text fallback image supplies every bounded-reader input field, with storage reserved only up to the text length plus k and no pattern-sized heap region.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_03.hex_82.Def_DynApproxIdx_Main_NativeRejectedLive
import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput

namespace DynApproxIdx.Main.NativeBoundedFallbackInputFromLive
open RangeTree.RAM SignatureArena OrderedNameTable
open NativeRejectedLive (Live)
open NativeBoundedFallbackQueryInput (Input cutoff)
open NativeEnterRejectedMode (pattern snapshot scratch)
open NativeFallbackEditFrame (base)
open NativeNumericFormation (wordsAt)

/-- A live fallback image and the residual query header yield the bounded reader input directly.
Only the text-dependent cutoff window must fit; no pattern-sized heap reservation is needed. -/
def Spec : Prop :=
  ∀ (R U inv B top k : ℕ) (t : Table) (L : List ParseSymbol) (old : Table)
    (T P tail : List ℕ) (κ : QKind) (s u : NatState),
    NativeRejectedLive.Live R U inv B top t L old T s → top ≤ inv → T.length+k≤U →
    (∀j∈P,j<R) → P.length<R → k<R → s.mem FixedScaleController.directory<R →
    u.input=P++tail → u.mem 0=P.length →
    u.mem 4=FixedScaleDispatch.tag (.qry κ P) → u.mem 5=T.length → u.mem 6=k →
    (∀j,128≤j → u.mem j=s.mem j) →
    Input R base (pattern U inv) (snapshot U inv) (scratch U inv) (s.mem FixedScaleController.directory)
      inv k T.length κ P tail u
end DynApproxIdx.Main.NativeBoundedFallbackInputFromLive


