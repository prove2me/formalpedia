-- Prove2me | solution 1 for NudgeCongestion.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:17:56.75348+00:00
-- url     : https://prove2.me/submissions/2e5db265-13b3-4b7e-9542-26ec8bb6a2e0

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_52.hex_36.Def_NudgeCongestion_MatchModel
import Theorems.hex_e9.hex_bf.Thm_NudgeCongestion_expected_adoption_max
import Theorems.hex_ae.hex_95.Thm_NudgeCongestion_adoption_upper_bound
import Theorems.hex_35.hex_9f.Thm_NudgeCongestion_safety_lower_bound

open NudgeCongestion in
theorem solution {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ) (q : ℕ → ℝ) (M : MatchModel S J) (L : ℝ)
    (Xs : Finset (S × J))
    (hA1 : Assumption1 Z q M) (hu : IsCNAUtility u) (hopt : IsCNAOpt Z C u Xs)
    (hsafe : IsSafeAlloc Z (expectationOracle M L) Xs) :
    ∃ m : ℝ,
      IsGreatest {v : ℝ | ∃ X : Finset (S × J), IsFeasible Z C X ∧
        v = expectedMatches M Z X} m ∧
      L * m ≤ expectedMatches M Z Xs := by
  classical
  have memFS : ∀ Y, Y ∈ feasibleSet Z C ↔ IsFeasible Z C Y := by
    intro Y; simp only [feasibleSet, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  obtain ⟨Xm, hXm, hmax⟩ := Finset.exists_max_image (feasibleSet Z C) (expectedMatches M Z)
    ⟨Xs, (memFS Xs).2 hopt.1⟩
  have hXmf := (memFS Xm).1 hXm
  have hnn : ∀ X, 0 ≤ expectedMatches M Z X := fun X =>
    tsum_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  refine ⟨expectedMatches M Z Xm, ⟨⟨Xm, hXmf, rfl⟩, ?_⟩, ?_⟩
  · rintro v ⟨X, hX, rfl⟩; exact hmax X ((memFS X).2 hX)
  · rcases lt_or_ge L 0 with hL | hL
    · have := hnn Xm; have := hnn Xs; nlinarith
    · have h1 := adoption_upper_bound Z C q M hA1 Xm hXmf
      have h2 := (expected_adoption_max Z C u q Xs hA1.1 hA1.2.1 hA1.2.2.1 hu hopt).2 Xm hXmf
      have h3 := safety_lower_bound Z q M L hA1 Xs hopt.1.1 hsafe
      calc L * expectedMatches M Z Xm ≤ L * ∑ i : S, q (numNudges Xs i) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hL
        _ ≤ _ := h3
