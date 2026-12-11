-- Prove2me | Definitions.hex_2e.hex_dd.Def_DynApproxIdx_Main_NativeOverhangWindow
-- name    : DynApproxIdx_Main_NativeOverhangWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:51:44.18367+00:00
-- url     : https://prove2.me/theorems/2eddfb50-7755-57e4-9088-41de36b83478
-- title:
--   Cover a pattern longer than the text with one short-window search
-- statement:
--   The full-text window includes every occurrence. When the pattern is longer than the text and exceeds the error budget, at most k candidate starts remain, and the window list yields the exact answer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a5.hex_92.Def_DynApproxIdx_Main_NativeEmitQueryBuffer
import Definitions.hex_64.hex_36.Def_DynApproxIdx_Main_DirectQueryRAM

namespace DynApproxIdx.Main.NativeOverhangWindow
open NativeEmitQueryBuffer (chosen)
open NativeApproximateWindow (answers)

def Spec : Prop :=
  ∀ (k : ℕ) (P T : List ℕ) (κ : QKind),k < P.length → T.length < P.length →
    let out:=answers k P T κ 0 T.length
    out.Nodup ∧ out.length≤k ∧ (∀j∈out,j≤T.length) ∧ AnswerOK k P T (chosen (reportingKind κ) out) κ
end DynApproxIdx.Main.NativeOverhangWindow


