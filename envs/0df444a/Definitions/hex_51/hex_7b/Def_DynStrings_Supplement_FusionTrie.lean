-- Prove2me | Definitions.hex_51.hex_7b.Def_DynStrings_Supplement_FusionTrie
-- name    : DynStrings_Supplement_FusionTrie
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T23:26:13.816774+00:00
-- url     : https://prove2.me/theorems/517bd6fa-e5b0-540a-8f64-4ac3fdcdf0b0
-- title:
--   Compressed-trie branch positions and wildcard matches
-- statement:
--   A compressed-trie row cares about a position exactly when another stored key witnesses branching at that position. Matching a query means agreeing in all the row’s cared-for positions.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Section 2, Lemma 1, and Section 3.1. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Mathlib

namespace DynStrings.Supplement.FusionTrie

/-- The branch on a compressed-trie path shared by the two keys before
they split. It is used only for distinct keys. -/
def branchBit (a b : ℕ) : ℕ := (a ^^^ b).log2

/-- A query matches the row of a stored key if it takes every branch
on that key's path. Each such branch has a witness on the other side. -/
def Matches (keys : Finset ℕ) (query key : ℕ) : Prop :=
  key ∈ keys ∧ ∀ other ∈ keys, other ≠ key →
    query.testBit (branchBit key other) = key.testBit (branchBit key other)

def agreeAbove (a b pivot : ℕ) : Prop :=
  ∀ i, pivot < i → a.testBit i = b.testBit i

/-- Clear the positions below a chosen bit. -/
def clearBelow (x j : ℕ) : ℕ := (x >>> j) <<< j

/-- Set the positions below a chosen bit. -/
def setBelow (x j : ℕ) : ℕ := x ||| (2 ^ j - 1)

/-- A position is tested on a key's path when an existing key witnesses
the other child of the branch at that position. -/
def Cares (keys : Finset ℕ) (key bit : ℕ) : Prop :=
  ∃ other ∈ keys, other ≠ key ∧ branchBit key other = bit

/-- Strict rank in the underlying set, including queries outside the set. -/
def keyRank (keys : Finset ℕ) (query : ℕ) : ℕ := (keys.filter (· < query)).card

end DynStrings.Supplement.FusionTrie


