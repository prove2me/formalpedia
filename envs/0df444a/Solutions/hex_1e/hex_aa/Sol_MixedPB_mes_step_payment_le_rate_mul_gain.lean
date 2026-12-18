-- Prove2me | solution 1 for MixedPB.mes_step_payment_le_rate_mul_gain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:02:22.640735+00:00
-- url     : https://prove2.me/submissions/8cbad2eb-fff6-403a-be33-aa795289c485

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (ρ : ℝ)
    (hsel : MESSelects I μ s p ρ) (i : Fin n) :
    s.remaining i - (mesNext I μ s p ρ).remaining i ≤
      ρ * (voterSatisfaction I μ i (mesNext I μ s p ρ).chosen - voterSatisfaction I μ i s.chosen) := by
  have hp : p ∉ s.chosen := hsel.1.1
  have hsat : voterSatisfaction I μ i (mesNext I μ s p ρ).chosen =
      voterSatisfaction I μ i s.chosen + (if p ∈ I.approvals i then μ p else 0) := by
    simp only [voterSatisfaction, mesNext]
    rw [Finset.sum_insert hp, add_comm]
  rw [hsat]
  simp only [mesNext]
  by_cases hi : i ∈ supporters I p
  · have hpi : p ∈ I.approvals i := by simpa [supporters] using hi
    simp only [if_pos hi, if_pos hpi]
    have := min_le_right (s.remaining i) (ρ * μ p)
    linarith
  · have hpi : p ∉ I.approvals i := by simpa [supporters] using hi
    simp only [if_neg hi, if_neg hpi]
    simp
