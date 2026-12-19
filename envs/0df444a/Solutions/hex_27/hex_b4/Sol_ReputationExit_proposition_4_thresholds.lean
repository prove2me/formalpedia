-- Prove2me | solution 1 for ReputationExit.proposition_4_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:43:05.19303+00:00
-- url     : https://prove2.me/submissions/f929c39f-9165-42ef-a31c-5963ed09f0e1

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore

set_option autoImplicit false



namespace ReputationExit.CSAux

open ChainStore

theorem thresholds_main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Ioc (0 : ℝ) (1 / 3)) :
    2 < K δ η ∧
    0 < epsilonBar δ η ∧ epsilonBar δ η < epsilonS δ η ∧ epsilonS δ η < 1 - η ∧
    (ε * (2 + 2 * ε / (1 - ε)) < ε * K δ η ↔ ε < epsilonBar δ η) ∧
    2 + 2 * epsilonBar δ η / (1 - epsilonBar δ η) = K δ η ∧
    (ε ≤ epsilonBar δ η →
      (1 - η / 2) * (2 + 2 * ε / (1 - ε)) < (1 - η) * ((2 - δ) + K δ η)) := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hη0, hη3⟩ := hη
  have hηK : η * K δ η = (1 - η) * (2 - δ) := by unfold K; field_simp
  have hK2 : 2 < K δ η := by
    have : η * 2 < η * K δ η := by rw [hηK]; nlinarith
    exact lt_of_mul_lt_mul_left this hη0.le
  have hK0 : 0 < K δ η := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have hV : 2 + 2 * ε / (1 - ε) = 2 / (1 - ε) := by field_simp; ring
  have hbar : epsilonBar δ η = 1 - 2 / K δ η := rfl
  have h2K : 2 / K δ η < 1 := (div_lt_one hK0).2 hK2
  have h1b : 1 - epsilonBar δ η = 2 / K δ η := by rw [hbar]; ring
  have h1b0 : 0 < 1 - epsilonBar δ η := by rw [h1b]; positivity
  refine ⟨hK2, by rw [hbar]; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · unfold epsilonS
    rw [hbar, lt_div_iff₀ (by linarith)]
    field_simp
    nlinarith
  · unfold epsilonS
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · rw [hV, mul_lt_mul_iff_of_pos_left hε0, div_lt_iff₀ h1e, hbar]
    constructor
    · intro h
      have : 2 / K δ η < 1 - ε := by rw [div_lt_iff₀ hK0]; linarith
      linarith
    · intro h
      have : 2 / K δ η < 1 - ε := by linarith
      rw [div_lt_iff₀ hK0] at this; linarith
  · have := h1b0.ne'
    rw [show 2 + 2 * epsilonBar δ η / (1 - epsilonBar δ η) = 2 / (1 - epsilonBar δ η) by
      field_simp; ring, h1b]
    field_simp
  · intro hle
    rw [hV]
    have hle' : 2 / (1 - ε) ≤ K δ η := by
      rw [div_le_iff₀ h1e]
      have : 2 / K δ η ≤ 1 - ε := by rw [hbar] at hle; linarith
      rw [div_le_iff₀ hK0] at this; linarith
    have hR : (1 - η) * ((2 - δ) + K δ η) = K δ η := by nlinarith
    rw [hR]
    have : (1 - η / 2) * (2 / (1 - ε)) ≤ (1 - η / 2) * K δ η :=
      mul_le_mul_of_nonneg_left hle' (by linarith)
    nlinarith

end ReputationExit.CSAux


open ReputationExit ReputationExit.ChainStore in
theorem solution (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Ioc (0 : ℝ) (1 / 3)) :
    2 < K δ η ∧
    0 < epsilonBar δ η ∧ epsilonBar δ η < epsilonS δ η ∧ epsilonS δ η < 1 - η ∧
    (ε * (2 + 2 * ε / (1 - ε)) < ε * K δ η ↔ ε < epsilonBar δ η) ∧
    2 + 2 * epsilonBar δ η / (1 - epsilonBar δ η) = K δ η ∧
    (ε ≤ epsilonBar δ η →
      (1 - η / 2) * (2 + 2 * ε / (1 - ε)) < (1 - η) * ((2 - δ) + K δ η)) :=
  ReputationExit.CSAux.thresholds_main δ ε η hδ hε hη
