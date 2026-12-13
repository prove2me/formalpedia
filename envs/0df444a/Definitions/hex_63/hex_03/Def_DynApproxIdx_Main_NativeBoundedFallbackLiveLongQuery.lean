-- Prove2me | Definitions.hex_63.hex_03.Def_DynApproxIdx_Main_NativeBoundedFallbackLiveLongQuery
-- name    : DynApproxIdx_Main_NativeBoundedFallbackLiveLongQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T18:17:27.537992+00:00
-- url     : https://prove2.me/theorems/6303a37d-6db3-5faa-af40-ce53f13df100
-- title:
--   Oversized fallback queries run from the live index without changing its heap
-- statement:
--   A residual query above the occurrence cutoff can run from a live raw-text fallback image: it returns no matches, consumes the pattern, and leaves all high heap cells unchanged.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_46.hex_07.Def_DynApproxIdx_Main_NativeBoundedFallbackInputFromLive
import Definitions.hex_45.hex_0e.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryLongKeepBare

namespace DynApproxIdx.Main.NativeBoundedFallbackLiveLongQuery
open RangeTree.RAM SignatureArena OrderedNameTable
open NativeRejectedLive (Live)
open NativeBoundedFallbackQueryInput (cutoff)
open NativeEnterRejectedMode (pattern snapshot scratch)
open NativeFallbackEditFrame (base)

/-- A live fallback query above the occurrence cutoff can run to completion without a
pattern-sized heap buffer or any mutation of the live heap. -/
def Spec : Prop :=
  ∀ (R U inv B top k : ℕ) (t : Table) (L : List ParseSymbol) (old : Table)
    (T P tail : List ℕ) (κ : QKind) (s u : NatState),
    NativeRejectedLive.Live R U inv B top t L old T s → top ≤ inv → T.length+k≤U →
    (∀j∈P,j<R) → P.length<R → k<R → s.mem FixedScaleController.directory<R →
    u.input=P++tail → u.mem 0=P.length →
    u.mem 4=FixedScaleDispatch.tag (.qry κ P) → u.mem 5=T.length → u.mem 6=k →
    (∀j,128≤j → u.mem j=s.mem j) → cutoff κ T.length k<P.length →
    ∃ (ticks : ℕ) (d : NatState),
      ticks≤4*P.length+18+NativeBoundedFallbackQueryRAM.fallbackTime none P.length T.length k κ ∧
      BEval R (NativeBoundedFallbackQueryRAM.program base) u ticks d ∧
      AnswerOK k P T [] κ ∧ d.input=tail ∧ d.output=u.output ∧
      ∀j,128≤j → d.mem j=u.mem j
end DynApproxIdx.Main.NativeBoundedFallbackLiveLongQuery


