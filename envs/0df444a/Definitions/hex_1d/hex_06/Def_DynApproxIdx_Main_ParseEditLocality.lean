-- Prove2me | Definitions.hex_1d.hex_06.Def_DynApproxIdx_Main_ParseEditLocality
-- name    : DynApproxIdx_Main_ParseEditLocality
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:02:48.54313+00:00
-- url     : https://prove2.me/theorems/1d063749-3cb2-57ed-8393-816f5f0a84fc
-- title:
--   One contiguous replacement across shared recompression levels
-- statement:
--   Apply a specified finite list of shared run and half-compression partitions to a string. A contiguous replacement consists of two words with a common prefix and suffix, and explicit upper bounds on the two replaced lengths.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5, the RunCompress and HalfCompress operators and the local behavior of a fragment under concatenation or splitting. A deterministic stability bound for the actual shared operators.

import Definitions.hex_94.hex_46.Def_DynApproxIdx_Main_SharedRecompression

namespace DynApproxIdx.Main

/-- Apply the specified shared run/half rounds to one version of a string. -/
def parseRounds (s : List ParseSymbol) (masks : List (Finset ParseSymbol)) : List ParseSymbol :=
  masks.foldl (fun w side => halfLevel side (runLevel w)) s

/-- Two versions agree outside the replacement of one consecutive region;
the lengths count the affected symbols in each respective version. -/
def ParseEdit (a b : List ParseSymbol) (oldSize newSize : ℕ) : Prop :=
  ∃ p u v s : List ParseSymbol, a=p++u++s ∧ b=p++v++s ∧ u.length≤oldSize ∧ v.length≤newSize

end DynApproxIdx.Main


