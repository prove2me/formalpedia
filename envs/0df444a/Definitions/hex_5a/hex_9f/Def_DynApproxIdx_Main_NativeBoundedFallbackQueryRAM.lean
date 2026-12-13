-- Prove2me | Definitions.hex_5a.hex_9f.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAM
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryRAM
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T17:27:42.267539+00:00
-- url     : https://prove2.me/theorems/5a9fe63f-b079-543d-b088-58cffc020ff2
-- title:
--   Bounded fallback query execution with streaming oversized handling
-- statement:
--   The bounded fallback query first routes the pattern using the Hamming or edit length cutoff. Oversized patterns are drained and return the empty answer. For shorter patterns, the query is decoded into exact raw-search arguments, the saved text representation is materialized into the query workspace, and the raw matcher emits precisely the approximate occurrence list. The result is a single word-RAM command with the correct answer and cost bounded by the streaming ingress plus snapshot materialization and raw search.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM fallback query implementation; exact raw matcher and snapshot materialization.

import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput
import Definitions.hex_29.hex_3d.Def_DynApproxIdx_Main_NativeSnapshotFallback
import Definitions.hex_e1.hex_4f.Def_DynApproxIdx_Main_NativeEmptyAnswerSkip

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryRAM
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeRawSearch (Args answersFrom)

def program (frame : ℕ) := Cmd.seq (NativeBoundedFallbackQueryInput.program frame) NativeEmptyAnswerSkip.program
def fallbackTime (x : Option SignatureArena.Bin) (m n k : ℕ) (κ : QKind) :=
  NativeRawSnapshot.work x n+NativeRawSearch.work m n k κ

structure Input (R frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState) : Prop where
  read : NativeBoundedFallbackQueryInput.Input R frame a b tmp root inv k T.length κ P tail s
  snapshot : ∀u,Args u k P.length T.length (reportingKind κ) → u.mem 16=a → u.mem 17=b →
    u.mem 37=tmp → u.mem 40=root → u.mem 48=inv →
    u.mem 31=(if ShortWindow.canEdit κ then 1 else 0) → wordsAt u.mem a P →
    NativeSnapshotFallback.Input R B top root inv a b tmp k x names P T κ u

def Spec : Prop :=
  (∀ (R frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
      (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState),
    Input R frame B top root inv a b tmp k x names P T tail κ s →
    ∃i d out, i≤4*P.length+18+fallbackTime x P.length T.length k κ ∧
      BEval R (program frame) s i d ∧ AnswerOK k P T out κ ∧
      d.input=tail ∧ d.output=s.output++out ∧
      ((NativeBoundedFallbackQueryInput.cutoff κ T.length k<P.length ∧ out=[]) ∨
       (P.length≤NativeBoundedFallbackQueryInput.cutoff κ T.length k ∧
        out=answersFrom k P T κ 0 (T.length+1)))) ∧
    ∀frame,(program frame).room
end DynApproxIdx.Main.NativeBoundedFallbackQueryRAM


