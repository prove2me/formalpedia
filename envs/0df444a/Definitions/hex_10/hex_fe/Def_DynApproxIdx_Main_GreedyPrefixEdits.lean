-- Prove2me | Definitions.hex_10.hex_fe.Def_DynApproxIdx_Main_GreedyPrefixEdits
-- name    : DynApproxIdx_Main_GreedyPrefixEdits
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:44:06.62813+00:00
-- url     : https://prove2.me/theorems/10fee207-9114-555f-8779-f54ce70d8724
-- title:
--   Greedy LCP search for prefix edit distance
-- statement:
--   After each longest common prefix, recursively try the three possible edits at a mismatch. For each dictionary string the number of successful searches is positive exactly when some prefix has published edit distance at most k from the pattern. There are at most 3^k successes and at most (3^(k+1)-1)/2 common-prefix calls, including for empty strings.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2 (per-identifier semantics and edit multiplicity). Cole, Gottlieb and Lewenstein, STOC 2004, Section 3.

import Definitions.hex_04.hex_74.Def_DynApproxIdx_Main_Strings

namespace DynApproxIdx.Main.GreedyPrefix

/-- Drop the longest common prefix. This is the one LCP lookup at a search node. -/
def strip : List ℕ → List ℕ → List ℕ × List ℕ
  | x::xs,y::ys => if x=y then strip xs ys else (x::xs,y::ys)
  | xs,ys => (xs,ys)

/-- Number of successful branches for this one dictionary identifier. The search
stops on exhausting the pattern; the dictionary word may have an arbitrary suffix. -/
def reports : ℕ → List ℕ → List ℕ → ℕ
  | 0,p,s => if (strip p s).1.isEmpty then 1 else 0
  | k+1,p,s => match strip p s with
    | ([],_) => 1
    | (_::xs,[]) => reports k xs []
    | (x::xs,y::ys) => reports k xs (y::ys) + reports k (x::xs) ys + reports k xs ys

/-- Number of LCP calls in the same recursive search, including failed leaves. -/
def calls : ℕ → List ℕ → List ℕ → ℕ
  | 0,_,_ => 1
  | k+1,p,s => match strip p s with
    | ([],_) => 1
    | (_::xs,[]) => 1 + calls k xs []
    | (x::xs,y::ys) => 1 + calls k xs (y::ys) + calls k (x::xs) ys + calls k xs ys

end DynApproxIdx.Main.GreedyPrefix


