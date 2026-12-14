-- Prove2me | Definitions.hex_01.hex_15.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMFramed
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryRAMFramed
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T23:48:06.462341+00:00
-- url     : https://prove2.me/theorems/011554b3-1e85-5c31-b903-b16cdf9518dc
-- title:
--   Exact answer semantics of the bounded fallback query
-- statement:
--   The bounded fallback query either drains a pattern longer than the text-dependent cutoff and returns the empty answer, or reads the bounded pattern, snapshots the raw text and reports exactly the occurrences. Its input callback guarantees the text and tree remain available outside the written buffers.
-- source:
--   Dynamic Approximate Text Indexing, Section 9, raw-text fallback query and pattern cutoff.

import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput
import Definitions.hex_29.hex_3d.Def_DynApproxIdx_Main_NativeSnapshotFallback
import Definitions.hex_e1.hex_4f.Def_DynApproxIdx_Main_NativeEmptyAnswerSkip

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryRAMFramed
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeRawSearch (Args answersFrom)

def program (frame : ℕ) := Cmd.seq (NativeBoundedFallbackQueryInput.program frame) NativeEmptyAnswerSkip.program
def fallbackTime (x : Option SignatureArena.Bin) (m n k : ℕ) (κ : QKind) :=
  NativeRawSnapshot.work x n+NativeRawSearch.work m n k κ
def frameScratch : List ℕ := NativeBoundedFallbackQueryInput.scratch ++ List.range 64

structure Input (R frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState) : Prop where
  read : NativeBoundedFallbackQueryInput.Input R frame a b tmp root inv k T.length κ P tail s
  snapshot : ∀u,Args u k P.length T.length (reportingKind κ) → u.mem 16=a → u.mem 17=b →
    u.mem 37=tmp → u.mem 40=root → u.mem 48=inv →
    u.mem 31=(if ShortWindow.canEdit κ then 1 else 0) → wordsAt u.mem a P →
    (∀j,j∉frameScratch → (j<a ∨ a+P.length≤j) → u.mem j=s.mem j) →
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
end DynApproxIdx.Main.NativeBoundedFallbackQueryRAMFramed


