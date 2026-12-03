-- Prove2me | solution 1 for EfronBroadcast.Main.bisect_security
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T19:54:06.313162+00:00
-- url     : https://prove2.me/submissions/dc3f022c-d734-46a7-98ca-150bf845fd0d

import Mathlib
import Definitions.hex_0c.hex_c5.Def_EfronBroadcast_Main_Bisect
import Theorems.hex_97.hex_16.Thm_EfronBroadcast_Main_split_distinctness
import Theorems.hex_fc.hex_b5.Thm_EfronBroadcast_Main_split_validity
import Theorems.hex_a0.hex_35.Thm_EfronBroadcast_Main_bisect_complexity
set_option autoImplicit false

open EfronBroadcast.Main in
/-- Theorem 8, p. 8 (PDF p. 9): reduction to Claims 17, 18 and 19. -/
theorem solution :
    ∃ C : ℕ, 0 < C ∧ ∀ k t : ℕ, t < 2 ^ k → ∀ q : Party (2 ^ k),
      ∀ A : Finset (Fin (2 ^ k)), ∀ P : List (Party (2 ^ k)),
      ∀ W : Party (2 ^ k) → Finset (Fin (2 ^ k)), ∀ adv : BisectAdversary (2 ^ k),
      IsTBounded adv.corruptions t → SplitInput adv.corruptions A P W →
      let history := bisectHistory k q A P W adv k
      SplitOutput adv.corruptions q A P W (bisectOutput k q A P W adv) ∧
      bisectRounds history = 2 * k ∧
      (IsCorrect adv.corruptions q → bisectReceiverBits history ≤ C * P.length * k ^ 2) ∧
      (∀ p ∈ P, IsCorrect adv.corruptions p → bisectSenderBits history p ≤ C * k ^ 2) := by
  obtain ⟨C, hC, hcx⟩ := bisect_complexity
  refine ⟨C, hC, ?_⟩
  intro k t ht q A P W adv ha hi
  obtain ⟨h1, h2, h3⟩ := hcx k t ht q A P W adv ha hi
  refine ⟨?_, h1, h2, h3⟩
  intro hq
  obtain ⟨d1, d2⟩ := split_distinctness k t ht q A P W adv ha hi hq
  exact ⟨d1, d2, split_validity k t ht q A P W adv ha hi hq⟩
