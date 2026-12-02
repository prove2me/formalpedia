-- Prove2me | solution 1 for BipartiteVRM.Competitive.Supplement.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-01T15:27:43.804516+00:00
-- url     : https://prove2.me/submissions/a3cf1110-2fb0-4598-88b2-5a622e9e34d6

import Definitions.hex_61.hex_74.Def_BipartiteVRM_Competitive_Supplement_Paths

set_option autoImplicit false

open BipartiteVRM BipartiteVRM.Competitive BipartiteVRM.Competitive.Supplement
open MatchingDelays.Linear (Instance Edge)

/-- Outside the symmetric difference, e lies in both of A, B or in neither. -/
lemma symmD_outside_iff {A B : Matching} (e : Edge) :
    e ∉ symmD A B ↔ (e ∈ A ↔ e ∈ B) := by
  simp [symmD, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- In the symmetric difference, e lies in exactly one of A, B. -/
lemma symmD_member_iff {A B : Matching} (e : Edge) :
    e ∈ symmD A B ↔ (e ∈ A ↔ e ∉ B) := by
  simp [symmD, Finset.mem_sdiff, Finset.mem_union]
  tauto

namespace P2MHole01_f46841ae
theorem solution (D : Edge → ℝ) (γ : ℝ) (A B : Matching) (e : Edge) (h : e ∈ A ↔ e ∈ B) :
  switchCost D γ A e = switchCost D γ B e := by
  simp [switchCost, h]
end P2MHole01_f46841ae

/-- On the same side of A and B, the switching cost of e is the same for both. -/
lemma switchCost_same_side (D : Edge → ℝ) (γ : ℝ) (A B : Matching) (e : Edge)
    (h : e ∈ A ↔ e ∈ B) :
    switchCost D γ A e = switchCost D γ B e := by
  (first | exact P2MHole01_f46841ae.solution D γ A B e h | (apply P2MHole01_f46841ae.solution <;> assumption))

namespace P2MHole02_16fa9c1b
theorem solution (D : Edge → ℝ) (γ : ℝ) (A B : Matching) (e : Edge) (h : e ∈ A ↔ e ∉ B) :
  switchCost D γ A e + switchCost D γ B e = (γ - (1 : ℝ)) * D e := by
  by_cases hA : e ∈ A
  · by_cases hB : e ∈ B
    · exfalso
      exact (h.1 hA) hB
    · simp [switchCost, hA, hB]
      ring
  · by_cases hB : e ∈ B
    · simp [switchCost, hA, hB]
      ring
    · exfalso
      exact hA (h.2 hB)
end P2MHole02_16fa9c1b

-- riskiest
/-- On opposite sides of A and B, the two switching costs of e add up to (γ − 1) D e. -/
lemma switchCost_opposite_side (D : Edge → ℝ) (γ : ℝ) (A B : Matching) (e : Edge)
    (h : e ∈ A ↔ e ∉ B) :
    switchCost D γ A e + switchCost D γ B e = (γ - 1) * D e := by
  (first | exact P2MHole02_16fa9c1b.solution D γ A B e h | (apply P2MHole02_16fa9c1b.solution <;> assumption))

/-- Lemma 5.4, p. 16, both parts. -/
theorem solution (D : Edge → ℝ) (γ : ℝ) (M M' : Matching)
    (hM : IsMatching M) (hM' : IsMatching M') :
    (∀ e, e ∉ symmD M M' → switchCost D γ M' e = switchCost D γ M e) ∧
    (∀ e ∈ symmD M M', switchCost D γ M e + switchCost D γ M' e = (γ - 1) * D e) := by
  constructor
  · intro e he
    rw [symmD_outside_iff] at he
    exact (switchCost_same_side D γ M M' e he).symm
  · intro e he
    rw [symmD_member_iff] at he
    exact switchCost_opposite_side D γ M M' e he
