-- Prove2me | Definitions.hex_42.hex_a3.Def_KeychainProblem_MatchingAuction
-- name    : KeychainProblem_MatchingAuction
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T17:51:05.205879+00:00
-- url     : https://prove2.me/theorems/42a3dab6-7879-5d97-8058-6ee9b7774eb9
-- title:
--   The antichain auction of a weighted laminar matching instance
-- statement:
--   Every left vertex becomes a buyer and every right vertex an item. For buyer $i$, write $g_{ij}$ for the nonnegative part of the edge weight, with value zero when the edge is absent. The valuation of a bundle is
--   $$
--   v_i(S)=\max_{A\in \mathrm{AC}(S)} \sum_{j\in A} g_{ij}.
--   $$
--   The family $\mathrm{AC}(S)$ consists of subsets whose items have pairwise disjoint type sets. The empty set is eligible for every bundle. The answer-length bound is a parameter of the auction.
-- source:
--   Deo-Campo Vuong et al., arXiv:2509.06187v2, Section 3.2, Step 3, pp. 12–14, Definition 5 and proof of Lemma 2.

import Definitions.hex_3b.hex_d0.Def_KeychainProblem_Auctions

namespace KeychainProblem.MatchingAuction

/-- Items without a usable positive-weight edge contribute zero to this buyer. -/
def gain (J : MWLMInst) (i : Fin J.a) (j : Fin J.b) : ℚ :=
  if J.E i j then max (J.w i j) 0 else 0

/-- All antichains contained in the given bundle. -/
def choices (J : MWLMInst) (S : Finset (Fin J.b)) : Finset (Finset (Fin J.b)) :=
  S.powerset.filter fun A => ∀ i ∈ A, ∀ j ∈ A, i ≠ j → J.T i ∩ J.T j = ∅

private theorem empty_choice (J : MWLMInst) (S : Finset (Fin J.b)) : ∅ ∈ choices J S := by
  simp [choices]

/-- Maximum weight of an antichain in a bundle, after dropping unavailable or negative edges. -/
def valuation (J : MWLMInst) (i : Fin J.a) (S : Finset (Fin J.b)) : ℚ :=
  (choices J S).sup' ⟨∅,empty_choice J S⟩ fun A => ∑ j ∈ A, gain J i j

/-- The auction with keys on the buyer side and right vertices as goods. -/
def auction (J : MWLMInst) (B : ℕ) : CAInst := ⟨J.a,J.b,B,valuation J⟩

end KeychainProblem.MatchingAuction


