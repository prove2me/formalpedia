-- Prove2me | Definitions.hex_c6.hex_56.Def_DynApproxIdx_Main_FixedParseFamily
-- name    : DynApproxIdx_Main_FixedParseFamily
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:53:59.00811+00:00
-- url     : https://prove2.me/theorems/c656c939-ea3c-5c56-864d-001adcba5e88
-- title:
--   The fixed family of relevant strings and fragments for the parse lifetime bound
-- statement:
--   For advance scale s, collect the dummy word, every prefix text version of the external workload, and each query pattern of length at most 5s. Include all substrings in both orientations using canonical terminal labels. Duplicate occurrences remain in the family and share all random side choices in each recompression round. On a restricted workload every pattern of length at most the encountered text length plus k occurs in this family.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3.2 and 5, and Appendix B, lines 2309–2343, pp. 57–58 (PDF pp. 59–60). An explicit simultaneous parse-depth bound for the oblivious family, independent of the order of its internal lookups.

import Definitions.hex_94.hex_46.Def_DynApproxIdx_Main_SharedRecompression
import Definitions.hex_a4.hex_58.Def_DynApproxIdx_Main_RestrictedIndex

namespace DynApproxIdx.Main

/-- All text prefix versions, the dummy word, and all query patterns small enough
to be inserted into the string collection of the fixed-scale index. The cutoff
5s includes every pattern of length at most |T|+k on the restricted workload. -/
def parseSources (s : ℕ) (σ : List Op) : List (List ℕ) :=
  List.replicate s 0 :: ((List.range (σ.length+1)).map (textAt σ) ++
    σ.filterMap (fun o => match o with
      | .qry _ P => if P.length ≤ 5*s then some P else none
      | _ => none))

/-- All fragments of a list, encoded in the terminal alphabet. Duplicate
occurrences may occur; they share all random side choices. -/
def fragmentForest (T : List ℕ) : ParseForest :=
  (List.range (T.length+1)).flatMap (fun a =>
    (List.range (T.length+1)).map (fun b => (PMEdits.Main.frag T a b).map ParseSymbol.letter))

/-- Appendix B's fixed family for an oblivious external workload, including all
fragments of every relevant version in both orientations. -/
def workloadForest (s : ℕ) (σ : List Op) : ParseForest :=
  (parseSources s σ).flatMap (fun T => fragmentForest T ++ fragmentForest T.reverse)

end DynApproxIdx.Main


