-- Prove2me | Definitions.hex_c6.hex_d4.Def_Prove2MePatternRankUnimodality
-- name    : Prove2MePatternRankUnimodality
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:58.666213+00:00
-- url     : https://prove2.me/theorems/c6d40562-13c2-5c0b-ad19-f7d98ce49393
-- title:
--   McNamara–Steingrímsson’s permutation-pattern interval with a rank dip — definitions
-- statement:
--   Permutations are zero-based lists with each allowed value once. Containment means order-isomorphic subsequence. Each distinct intermediate permutation contributes once to the rank determined by its length.
-- source:
--   McNamara and Steingrímsson, On the topology of the permutation pattern poset, Conjecture 9.4, https://doi.org/10.1016/j.jcta.2015.02.009

import Mathlib

namespace Prove2MePatternRankUnimodality

def IsPermutation (p : List ℕ) : Prop := p.Perm (List.range p.length)

def Pattern (p q : List ℕ) : Prop :=
  ∃ f : Fin p.length → Fin q.length, StrictMono f ∧
    ∀ i j, p.get i < p.get j ↔ q.get (f i) < q.get (f j)

def directSum (p q : List ℕ) : List ℕ := p ++ q.map (p.length + ·)

def layered (v : List ℕ) : List ℕ :=
  v.foldl (fun p n => directSum p (List.range n).reverse) []

def pointed (v : List ℕ) : List ℕ :=
  let p := layered v
  p.length :: p

def lowerEndpoint : List ℕ :=
  (List.replicate 1627 (pointed (List.replicate 33 2))).foldl directSum
    (pointed ((List.replicate 8 [1,1,1,2]).flatten ++ [1]))

def upperEndpoint : List ℕ :=
  (List.replicate 1628 (pointed (List.replicate 33 2))).foldl directSum
    (pointed ((List.replicate 8 [1,1,1,2]).flatten ++ [1]))

noncomputable def rankCount (p q : List ℕ) (r : ℕ) : ℕ :=
  Nat.card {v : List ℕ // IsPermutation v ∧ v.length = p.length + r ∧ Pattern p v ∧ Pattern v q}

end Prove2MePatternRankUnimodality


