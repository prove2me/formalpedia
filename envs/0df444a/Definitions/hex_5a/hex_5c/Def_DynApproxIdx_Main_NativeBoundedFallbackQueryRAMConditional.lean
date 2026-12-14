-- Prove2me | Definitions.hex_5a.hex_5c.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMConditional
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryRAMConditional
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T00:10:40.911335+00:00
-- url     : https://prove2.me/theorems/5a5cca1d-dcfa-55aa-9da5-e6c58be35f15
-- title:
--   Conditional snapshot interface for bounded fallback query RAM
-- statement:
--   A bounded fallback query RAM input requires a raw-text snapshot callback only when the query length is at or below the bounded cutoff. Oversized queries use the fixed-space streaming drain and need no pattern snapshot.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, bounded fallback query routes.

import Definitions.hex_f5.hex_ef.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafe

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryRAMConditional
open RangeTree.RAM SignatureArena
open NativeBoundedFallbackQueryRAMSafe (program fallbackTime)
open NativeNumericFormation (wordsAt)
open NativeRawSearch (Args answersFrom)

def cutoff (κ : QKind) (n k : ℕ) := NativeBoundedFallbackQueryInput.cutoff κ n k

structure Input (R frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState) : Prop where
  read : NativeBoundedFallbackQueryInput.Input R frame a b tmp root inv k T.length κ P tail s
  snapshot : ∀u, Args u k P.length T.length (reportingKind κ) → u.mem 16=a → u.mem 17=b →
    u.mem 37=tmp → u.mem 40=root → u.mem 48=inv →
    u.mem 31=(if ShortWindow.canEdit κ then 1 else 0) → wordsAt u.mem a P →
    (∀j,128≤j → (j<a ∨ a+P.length≤j) → u.mem j=s.mem j) →
    P.length≤cutoff κ T.length k →
    NativeSnapshotFallback.Input R B top root inv a b tmp k x names P T κ u

def Spec : Prop :=
  (∀ (R frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
      (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState),
    Input R frame B top root inv a b tmp k x names P T tail κ s →
    ∃i d out, i≤4*P.length+18+fallbackTime x P.length T.length k κ ∧
      BEval R (program frame) s i d ∧ AnswerOK k P T out κ ∧
      d.input=tail ∧ d.output=s.output++out ∧
      ((cutoff κ T.length k<P.length ∧ out=[]) ∨
       (P.length≤cutoff κ T.length k ∧ out=answersFrom k P T κ 0 (T.length+1)))) ∧
    ∀frame,(program frame).room
end DynApproxIdx.Main.NativeBoundedFallbackQueryRAMConditional


