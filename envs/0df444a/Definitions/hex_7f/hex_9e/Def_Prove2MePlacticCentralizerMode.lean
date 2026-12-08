-- Prove2me | Definitions.hex_7f.hex_9e.Def_Prove2MePlacticCentralizerMode
-- name    : Prove2MePlacticCentralizerMode
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:37:41.373678+00:00
-- url     : https://prove2.me/theorems/7f9e173c-ac15-50d6-87b6-3ef47b09eeef
-- title:
--   Sagan–Wilson asymptotic mode for plactic-centralizer coefficient rows — definitions
-- statement:
--   A word is packed if all letters from one through k occur. It centralizes one when the two concatenations are related by contextual Knuth moves. The binomial row starts at zero and solves the adjacent-sum identity from the packed counts.
-- source:
--   Sagan and Wilson, Centralizers in the plactic monoid, Conjecture 7.3(d), https://arxiv.org/abs/2410.20460

import Mathlib

namespace Prove2MePlacticCentralizerMode

inductive Knuth : List ℕ → List ℕ → Prop where
  | first (a b : List ℕ) (x y z : ℕ) (hxy : x ≤ y) (hyz : y < z) :
      Knuth (a ++ [x,z,y] ++ b) (a ++ [z,x,y] ++ b)
  | second (a b : List ℕ) (x y z : ℕ) (hxy : x < y) (hyz : y ≤ z) :
      Knuth (a ++ [y,x,z] ++ b) (a ++ [y,z,x] ++ b)

def CentralizesOne (w : List ℕ) : Prop :=
  Relation.EqvGen Knuth (w ++ [1]) ([1] ++ w)

noncomputable def packedCount (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Fin n → Fin k =>
    Function.Surjective f ∧ CentralizesOne (List.ofFn (fun i => (f i).val+1)))).card

noncomputable def row (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => (packedCount n (k+1) : ℤ) - row n k

end Prove2MePlacticCentralizerMode


