-- Prove2me | solution 1 for MixedPB.bos_ratio_lower_bound_and_equal_split_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:00:45.86528+00:00
-- url     : https://prove2.me/submissions/445f8ba0-e3c1-4080-8126-e39dbd7cb492

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (b : Fin n → ℝ) (p : P) :
    (∀ α ρ, BOSAffordable I b p α ρ →
      1 / ((supporters I p).card : ℝ) ≤ ρ ∧ ρ ≤ ρ / α) ∧
    ((∀ i ∈ supporters I p, I.cost p / ((supporters I p).card : ℝ) ≤ b i) →
      BOSAffordable I b p 1 (1 / ((supporters I p).card : ℝ))) := by
  have hc := I.cost_pos p
  have hne : (supporters I p).Nonempty := by
    obtain ⟨i, hi⟩ := I.support_nonempty p
    exact ⟨i, hi⟩
  have hk : (0 : ℝ) < (supporters I p).card := by exact_mod_cast hne.card_pos
  refine ⟨fun α ρ h => ?_, fun hb => ?_⟩
  · obtain ⟨hα0, hα1, hρ, heq⟩ := h
    have hle : ∑ i ∈ supporters I p, min (b i) (α * ρ * I.cost p)
        ≤ ∑ i ∈ supporters I p, α * ρ * I.cost p :=
      Finset.sum_le_sum fun i _ => min_le_right _ _
    rw [Finset.sum_const, nsmul_eq_mul, ← heq] at hle
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hk]
      have hαc : 0 < α * I.cost p := mul_pos hα0 hc
      nlinarith
    · rw [le_div_iff₀ hα0]; nlinarith
  · refine ⟨one_pos, le_rfl, by positivity, ?_⟩
    have hterm : ∀ i ∈ supporters I p,
        min (b i) (1 * (1 / ((supporters I p).card : ℝ)) * I.cost p)
          = I.cost p / ((supporters I p).card : ℝ) := by
      intro i hi
      rw [min_eq_right (by rw [one_mul, one_div_mul_eq_div]; exact hb i hi), one_mul,
        one_div_mul_eq_div]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hk.ne',
      one_mul]
