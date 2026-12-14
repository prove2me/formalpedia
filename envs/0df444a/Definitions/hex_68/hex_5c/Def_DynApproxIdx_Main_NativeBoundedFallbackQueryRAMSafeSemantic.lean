-- Prove2me | Definitions.hex_68.hex_5c.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafeSemantic
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafeSemantic
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T00:00:01.480345+00:00
-- url     : https://prove2.me/theorems/685c126a-d901-5ac8-88e0-cab5169bd102
-- title:
--   Semantics of the framed bounded fallback query RAM
-- statement:
--   Bounded fallback query RAM execution from a safe framed live snapshot: an oversized pattern returns the empty answer while draining in fixed space; a short pattern is materialized and searched exactly. Both routes consume the query input and preserve the promised machine frame.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, fallback query execution and bounded-space semantics.

import Definitions.hex_f5.hex_ef.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafe

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafeSemantic
open RangeTree.RAM SignatureArena
open NativeBoundedFallbackQueryRAMSafe (Input)
open NativeNumericFormation (wordsAt)
open NativeRawSearch (Args answersFrom)

def program (frame : ℕ) := NativeBoundedFallbackQueryRAMSafe.program frame
def fallbackTime (x : Option Bin) (m n k : ℕ) (κ : QKind) :=
  NativeRawSnapshot.work x n+NativeRawSearch.work m n k κ

def Spec : Prop :=
  (∀ (R frame B top root inv a b tmp k : ℕ) (x : Option Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState),
    Input R frame B top root inv a b tmp k x names P T tail κ s →
    ∃i d out, i≤4*P.length+18+fallbackTime x P.length T.length k κ ∧
      BEval R (program frame) s i d ∧ AnswerOK k P T out κ ∧
      d.input=tail ∧ d.output=s.output++out ∧
      ((NativeBoundedFallbackQueryInput.cutoff κ T.length k<P.length ∧ out=[]) ∨
       (P.length≤NativeBoundedFallbackQueryInput.cutoff κ T.length k ∧
        out=answersFrom k P T κ 0 (T.length+1)))) ∧
    ∀frame,(program frame).room
end DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafeSemantic


