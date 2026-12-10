-- Prove2me | Definitions.hex_e3.hex_d2.Def_DynApproxIdx_Main_ExactRawQuery
-- name    : DynApproxIdx_Main_ExactRawQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:42:17.357997+00:00
-- url     : https://prove2.me/theorems/e3d2046b-7eb0-5e97-b66c-54e802bcfeb9
-- title:
--   Validate raw-letter exhaustive answers for all query kinds
-- statement:
--   Raw prefix comparisons identify the true starting positions for every pattern length and query kind.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bd.hex_c1.Def_DynApproxIdx_Main_NativeRawSearch

namespace DynApproxIdx.Main.ExactRawQuery
open NativeRawSearch

def Semantics : Prop :=
  (∀ k P T κ i, i ≤ T.length → (hit k P T κ i=true ↔ i ∈ queryPositions k P T κ)) ∧
  ∀ k P T κ, AnswerOK k P T (answersFrom k P T κ 0 (T.length+1)) κ

end DynApproxIdx.Main.ExactRawQuery


