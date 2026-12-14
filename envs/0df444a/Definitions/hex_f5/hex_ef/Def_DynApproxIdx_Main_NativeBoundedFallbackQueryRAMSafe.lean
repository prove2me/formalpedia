-- Prove2me | Definitions.hex_f5.hex_ef.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafe
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafe
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:49:25.731951+00:00
-- url     : https://prove2.me/theorems/f5ef2e20-7e36-5e7d-8e51-86e90d530bf2
-- title:
--   A framed RAM contract for the bounded fallback query
-- statement:
--   The bounded fallback query reads the pattern into a short buffer and then queries the live text snapshot. The snapshot callback is required only when the query computation preserves the high memory containing that snapshot outside the pattern buffer. This framed condition is sufficient for the short route and can be established from a live fallback image.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9 and Appendix B.

import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput
import Definitions.hex_29.hex_3d.Def_DynApproxIdx_Main_NativeSnapshotFallback
import Definitions.hex_e1.hex_4f.Def_DynApproxIdx_Main_NativeEmptyAnswerSkip

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafe
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeRawSearch (Args answersFrom)

def program (frame : ℕ) := Cmd.seq (NativeBoundedFallbackQueryInput.program frame) NativeEmptyAnswerSkip.program
def fallbackTime (x : Option SignatureArena.Bin) (m n k : ℕ) (κ : QKind) :=
  NativeRawSnapshot.work x n+NativeRawSearch.work m n k κ

/-- The snapshot callback is only required for states whose high memory still agrees with the
entry image outside the materialized pattern buffer. This is exactly the frame preserved by the
short bounded reader, and is the form obtainable from a live fallback image. -/
structure Input (R frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState) : Prop where
  read : NativeBoundedFallbackQueryInput.Input R frame a b tmp root inv k T.length κ P tail s
  snapshot : ∀u,Args u k P.length T.length (reportingKind κ) → u.mem 16=a → u.mem 17=b →
    u.mem 37=tmp → u.mem 40=root → u.mem 48=inv →
    u.mem 31=(if ShortWindow.canEdit κ then 1 else 0) → wordsAt u.mem a P →
    (∀j,128≤j → (j<a ∨ a+P.length≤j) → u.mem j=s.mem j) →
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
end DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafe


