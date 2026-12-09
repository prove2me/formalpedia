-- Prove2me | Definitions.hex_57.hex_d5.Def_DynApproxIdx_Main_ErrataDivergence
-- name    : DynApproxIdx_Main_ErrataDivergence
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:54:55.644834+00:00
-- url     : https://prove2.me/theorems/57d53550-20ce-5e06-939c-1bf8550b18aa
-- title:
--   Query and dictionary transformations around a reference word
-- statement:
--   An explicit dispatch along any reference path preserves the successful branch count of the greedy prefix-edit search for every labeled dictionary entry. Dictionary-first divergence uses at most three precomputed edited strings; query-first divergence uses at most three edited queries or a direct report. At tied depth only the child sharing the next symbol retains the old error budget.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2; Cole, Gottlieb and Lewenstein, STOC 2004, Section 3 (errata trees).

import Definitions.hex_10.hex_fe.Def_DynApproxIdx_Main_GreedyPrefixEdits

namespace DynApproxIdx.Main.ErrataDivergence
abbrev Word := List ℕ

/-- Longest common prefix length, used to order the off-path subtrees of a reference string. -/
def lcp : Word → Word → ℕ
  | x::xs,y::ys => if x=y then 1+lcp xs ys else 0
  | _,_ => 0

/-- Precompute the dictionary strings for the three possible edits at a divergence
from the reference. If the dictionary string ends there, only insertion of the
reference letter is available. Copies preserve multiplicity. -/
def copies (r s : Word) : List Word :=
  let d := lcp r s
  let u := s.take d
  match r.drop d,s.drop d with
  | b::_,a::ss => [u++b::a::ss,u++ss,u++b::ss]
  | b::_,[] => [u++[b]]
  | [],_ => []

/-- At a query-first divergence, correct the query before searching unchanged
dictionary strings. An exhausted query is reported directly. -/
def patterns (r p : Word) : List Word :=
  let d := lcp r p
  let u := p.take d
  match r.drop d,p.drop d with
  | b::_,a::ps => [u++ps,u++b::a::ps,u++b::ps]
  | _,_ => []

/-- Process the single off-path position where both strings first leave the reference.
Only the child with the same leading symbol keeps the old edit budget. -/
def tied (k : ℕ) (ps ss : Word) : ℕ :=
  match ps,ss with
  | [],_ => 1
  | _::p,[] => GreedyPrefix.reports k p []
  | x::p,y::s => if x=y then GreedyPrefix.reports (k+1) p s else
      GreedyPrefix.reports k p (y::s) + GreedyPrefix.reports k (x::p) s + GreedyPrefix.reports k p s

/-- Dispatch an identifier to the dictionary-first, query-first or common-depth case. -/
def dispatch (k : ℕ) (r p s : Word) : ℕ :=
  let dp := lcp r p
  let ds := lcp r s
  if ds < dp then ((copies r s).map (GreedyPrefix.reports k p)).sum
  else if dp < ds then
    if dp = p.length then 1 else ((patterns r p).map (fun q => GreedyPrefix.reports k q s)).sum
  else tied k (p.drop dp) (s.drop ds)

end DynApproxIdx.Main.ErrataDivergence


