-- Prove2me | Definitions.hex_8e.hex_9b.Def_Prove2MeDisjointSquareBlocks
-- name    : Prove2MeDisjointSquareBlocks
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:25:14.835609+00:00
-- url     : https://prove2.me/theorems/8e9b6f8a-ffbc-5936-9dd4-5c46064194ca
-- title:
--   Ulas’s products of disjoint consecutive blocks that are squares — definitions
-- statement:
--   A starting offset a gives the positive integers a+1 through a+ℓ. Collections are finite sets of offsets. Disjointness is checked within each collection.
-- source:
--   Maciej Ulas, On products of disjoint blocks of consecutive integers, Conjecture 4, p. 333, https://www.e-periodica.ch/view/ens-001/2005/51/417

import Mathlib

namespace Prove2MeDisjointSquareBlocks

def block (length a : ℕ) : Finset ℕ := Finset.Icc (a + 1) (a + length)

def blockProduct (length a : ℕ) : ℕ := ∏ v ∈ block length a, v

def DisjointBlocks (length : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (block length a) (block length b)

end Prove2MeDisjointSquareBlocks


