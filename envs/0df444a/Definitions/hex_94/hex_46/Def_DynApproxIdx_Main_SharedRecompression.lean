-- Prove2me | Definitions.hex_94.hex_46.Def_DynApproxIdx_Main_SharedRecompression
-- name    : DynApproxIdx_Main_SharedRecompression
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:51:26.455918+00:00
-- url     : https://prove2.me/theorems/9446bcc5-c44b-5c6b-bd6e-caecbf32ecc7
-- title:
--   Shared randomized recompression of a forest of strings
-- statement:
--   A family of strings shares one uniform partition of its run symbols at each round. Each resulting parse spells its original string. The probability that some string still has two or more symbols after r independent rounds is at most (3/4)^r times the initial sum of the numbers of adjacent boundaries.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5, run compression and randomized half compression.

import Mathlib

namespace DynApproxIdx.Main

/-- Canonical symbols for the uncompressed parse levels. Run nodes of arity one
give retained symbols a uniform injective name at their next run-compression
level. All strings at a level use the same names. -/
inductive ParseSymbol where
  | letter (x : ℕ)
  | power (child : ParseSymbol) (arity : ℕ)
  | pair (left right : ParseSymbol)
  deriving DecidableEq

def ParseSymbol.spell : ParseSymbol → List ℕ
  | .letter x => [x]
  | .power x n => (List.replicate n x.spell).flatten
  | .pair x y => x.spell ++ y.spell

/-- Maximal positive runs, from left to right. -/
def parseRuns : List ParseSymbol → List (ParseSymbol × ℕ)
  | [] => []
  | x::xs =>
    match parseRuns xs with
    | [] => [(x,1)]
    | (y,n)::ys => if x=y then (x,n+1)::ys else (x,1)::(y,n)::ys

/-- RunCompress from Section 5. -/
def runLevel (s : List ParseSymbol) : List ParseSymbol :=
  (parseRuns s).map (fun p => .power p.1 p.2)

/-- HalfCompress replaces every left/right pair. Such boundaries are disjoint.
The same bipartition is used for every string in the collection at this level. -/
def halfLevel (left : Finset ParseSymbol) : List ParseSymbol → List ParseSymbol
  | [] => []
  | [x] => [x]
  | x::y::xs => if x∈left ∧ y∉left then .pair x y :: halfLevel left xs
                 else x :: halfLevel left (y::xs)

abbrev ParseForest := List (List ParseSymbol)

/-- The alphabet requiring fresh independent side choices for this round. -/
def forestAlphabet (f : ParseForest) : Finset ParseSymbol := (f.map runLevel).flatten.toFinset

/-- One complete run-compression and shared half-compression round. -/
def nextForest (f : ParseForest) (left : Finset ParseSymbol) : ParseForest :=
  f.map (fun s => halfLevel left (runLevel s))

/-- The sum of lengths minus one over the nonempty strings. It vanishes exactly
when every string has at most one top-level symbol. -/
def forestEdges (f : ParseForest) : ℕ := (f.map (fun s => s.length-1)).sum

/-- Exact probability that some string is still unfinished. Each round draws
one uniform subset of the entire active alphabet, shared across the family.
New levels use fresh draws. -/
def depthTail : ℕ → ParseForest → ℚ
  | 0,f => if 0 < forestEdges f then 1 else 0
  | n+1,f =>
    (∑ side ∈ (forestAlphabet f).powerset, depthTail n (nextForest f side)) /
      ((forestAlphabet f).powerset.card : ℚ)

end DynApproxIdx.Main


