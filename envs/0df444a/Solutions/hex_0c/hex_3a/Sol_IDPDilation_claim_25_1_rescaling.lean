-- Prove2me | solution 1 for IDPDilation.claim_25_1_rescaling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:23:23.742542+00:00
-- url     : https://prove2.me/submissions/9615628f-6ae5-4f8a-b5c4-ac045aa5ef63

import Mathlib

theorem solution {m Φ Ψ : ℕ} (v : Fin (m + 1) → ℤ) (hv0 : 0 < v 0) (hvΦ : v 0 ≤ Φ) :
    ∃ u : Fin (m + 1) → ℤ,
      (∀ c, ((u c : ℤ) : ℝ) = (((Finset.Icc 1 Φ).lcm id : ℕ) : ℝ) / (v 0 : ℝ) * (v c : ℝ)) ∧
      (Ψ : ℤ) * u 0 = (Ψ : ℤ) * ((Finset.Icc 1 Φ).lcm id : ℕ) ∧
      ∃ q : ℕ, 0 < q ∧ ∀ c, (Ψ : ℤ) * u c = (Ψ : ℤ) * (q * v c) := by
  set Ξ : ℕ := (Finset.Icc 1 Φ).lcm id with hΞ
  have hdvd : (v 0).toNat ∣ Ξ := by
    exact Finset.dvd_lcm (f := id) (show (v 0).toNat ∈ Finset.Icc 1 Φ by rw [Finset.mem_Icc]; omega)
  obtain ⟨q, hq⟩ := hdvd
  have hv0' : ((v 0).toNat : ℤ) = v 0 := by omega
  have hΞpos : 0 < Ξ := by
    apply Nat.pos_of_ne_zero
    rw [hΞ, Ne, Finset.lcm_eq_zero_iff]
    simp
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; omega
    · exact h
  refine ⟨fun c => (q : ℤ) * v c, ?_, ?_, q, hqpos, fun c => rfl⟩
  · intro c
    have hv0r : (v 0 : ℝ) ≠ 0 := by exact_mod_cast hv0.ne'
    have hΞr : (Ξ : ℝ) = (v 0 : ℝ) * q := by
      have : ((Ξ : ℕ) : ℤ) = v 0 * q := by rw [hq]; push_cast; rw [hv0']
      exact_mod_cast this
    push_cast
    rw [hΞr]; field_simp
  · show (Ψ : ℤ) * ((q : ℤ) * v 0) = (Ψ : ℤ) * (Ξ : ℤ)
    congr 1
    rw [hq]; push_cast; rw [hv0']; ring
