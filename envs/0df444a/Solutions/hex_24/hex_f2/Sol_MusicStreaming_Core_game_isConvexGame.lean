-- Prove2me | solution 1 for MusicStreaming.Core.game_isConvexGame
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-03T00:31:49.755662+00:00
-- url     : https://prove2.me/submissions/ae514c1d-7e26-4be4-8309-7ccb9cfda8c9

import Mathlib
import Definitions.hex_14.hex_a4.Def_Supermodularity_Cooperative_IsConvexGame
import Definitions.hex_c1.hex_64.Def_MusicStreaming_Core_Setting

open MusicStreaming MusicStreaming.Core
open MusicStreaming.Axioms

namespace P2MHole01_74e67606
theorem solution {n : ℕ} (t : Problem n) (j : ℕ) (hj : j ∈ t.support) : listened t j ≠ ∅ := by
  have hjn : t j ≠ 0 := by rwa [Finsupp.mem_support_iff] at hj
  have ⟨i, hi⟩ : ∃ i, t j i ≠ 0 := by
    by_contra h0
    push_neg at h0
    exact hjn (funext h0)
  have hmem : i ∈ listened t j := by
    rw [listened, Finset.mem_filter]
    exact ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩
  exact Finset.nonempty_iff_ne_empty.mp ⟨i, hmem⟩
end P2MHole01_74e67606

/-- A user in `t.support` (a nonzero column) played at least one artist, so its
listening set is not empty. -/
lemma listened_nonempty {n : ℕ} (t : MusicStreaming.Axioms.Problem n) (j : ℕ)
    (hj : j ∈ t.support) : MusicStreaming.Axioms.listened t j ≠ ∅ := by
  (first | exact P2MHole01_74e67606.solution t j hj | (apply P2MHole01_74e67606.solution <;> assumption))

namespace P2MHole02_84665ec5
theorem solution {n : ℕ} (t : Problem n) (S S' : Finset (Fin n)) :
  game t S + game t S' =
    ↑{j ∈ t.support | listened t j ⊆ S ∨ listened t j ⊆ S'}.card +
      ↑{j ∈ t.support | listened t j ⊆ S ∧ listened t j ⊆ S'}.card := by
  set P : ℕ → Prop := fun j => listened t j ⊆ S
  set Q : ℕ → Prop := fun j => listened t j ⊆ S'
  have hU : {j ∈ t.support | P j ∨ Q j} = t.support.filter P ∪ t.support.filter Q := by
    ext j
    simp
    tauto
  have hI : {j ∈ t.support | P j ∧ Q j} = t.support.filter P ∩ t.support.filter Q := by
    ext j
    simp
    tauto
  have hnn : (t.support.filter P).card + (t.support.filter Q).card =
      ({j ∈ t.support | P j ∨ Q j}).card + ({j ∈ t.support | P j ∧ Q j}).card := by
    simpa [hU, hI] using (Finset.card_union_add_card_inter (t.support.filter P) (t.support.filter Q)).symm
  simp only [game]
  norm_cast
end P2MHole02_84665ec5

-- riskiest
/-- `game S + game S'` written as the sum of the user coalitions whose listening set
is in `S` or in `S'` (first term) and in both (second term). -/
lemma game_sum_eq_union_inter {n : ℕ} (t : MusicStreaming.Axioms.Problem n) (S S' : Finset (Fin n)) :
    game t S + game t S' =
        ((t.support.filter (fun j => listened t j ⊆ S ∨ listened t j ⊆ S')).card : ℝ) +
        ((t.support.filter (fun j => listened t j ⊆ S ∧ listened t j ⊆ S')).card : ℝ) := by
  (first | exact P2MHole02_84665ec5.solution t S S' | (apply P2MHole02_84665ec5.solution <;> assumption))

namespace P2MHole03_86303ff5
theorem solution {n : ℕ} (t : Problem n) (S S' : Finset (Fin n)) :
  {j ∈ t.support | listened t j ⊆ S ∨ listened t j ⊆ S'}.card ≤ {j ∈ t.support | listened t j ⊆ S ∪ S'}.card := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  rcases hj with ⟨hmem, hsub⟩
  rcases hsub with hS | hS'
  · exact ⟨hmem, fun i hi => Finset.mem_union.mpr (Or.inl (hS hi))⟩
  · exact ⟨hmem, fun i hi => Finset.mem_union.mpr (Or.inr (hS' hi))⟩
end P2MHole03_86303ff5

/-- Every user counted in `S` or in `S'` is also counted in `S ∪ S'`
(the "either" user coalition is included in the `S ∪ S'` one). -/
lemma game_union_mono {n : ℕ} (t : MusicStreaming.Axioms.Problem n) (S S' : Finset (Fin n)) :
    (t.support.filter (fun j => listened t j ⊆ S ∨ listened t j ⊆ S')).card ≤
    (t.support.filter (fun j => listened t j ⊆ S ∪ S')).card := by
  (first | exact P2MHole03_86303ff5.solution t S S' | (apply P2MHole03_86303ff5.solution <;> assumption))

namespace P2MHole04_18e6a9a4
theorem solution {n : ℕ} (t : Problem n) (S S' : Finset (Fin n)) :
  {j ∈ t.support | listened t j ⊆ S ∧ listened t j ⊆ S'}.card = {j ∈ t.support | listened t j ⊆ S ∩ S'}.card := by
  rw [Finset.filter_congr (fun j hj => Finset.subset_inter_iff.symm)]
end P2MHole04_18e6a9a4

/-- "In `S` and in `S'`" is the same user coalition as "in `S ∩ S'`". -/
lemma game_inter_eq {n : ℕ} (t : MusicStreaming.Axioms.Problem n) (S S' : Finset (Fin n)) :
    (t.support.filter (fun j => listened t j ⊆ S ∧ listened t j ⊆ S')).card =
    (t.support.filter (fun j => listened t j ⊆ S ∩ S')).card := by
  (first | exact P2MHole04_18e6a9a4.solution t S S' | (apply P2MHole04_18e6a9a4.solution <;> assumption))

/-- §4, p. 13: the streaming game is a convex game: `v(∅) = 0` and `v` is supermodular,
`v(S) + v(S') ≤ v(S ∪ S') + v(S ∩ S')`. -/
theorem solution {n : ℕ} (t : MusicStreaming.Axioms.Problem n) :
    Supermodularity.Cooperative.IsConvexGame (game t) := by
  constructor
  · -- `v ∅ = 0`: a user's listening set is nonempty, so no `L^j ⊆ ∅`
    simp [game]
    intro x hx
    exact listened_nonempty t x (Finsupp.mem_support_iff.2 hx)
  -- supermodularity
  · intro S _ S' _
    calc
      game t S + game t S'
        = ((t.support.filter (fun j => listened t j ⊆ S ∨ listened t j ⊆ S')).card : ℝ) +
            ((t.support.filter (fun j => listened t j ⊆ S ∧ listened t j ⊆ S')).card : ℝ) :=
            game_sum_eq_union_inter t S S'
      _ ≤ ((t.support.filter (fun j => listened t j ⊆ S ∪ S')).card : ℝ) +
            ((t.support.filter (fun j => listened t j ⊆ S ∧ listened t j ⊆ S')).card : ℝ) :=
            add_le_add (Nat.cast_le.2 (game_union_mono t S S')) le_rfl
      _ = game t (S ∪ S') + game t (S ∩ S') := by
            rw [game_inter_eq t S S']
            simp [game]
