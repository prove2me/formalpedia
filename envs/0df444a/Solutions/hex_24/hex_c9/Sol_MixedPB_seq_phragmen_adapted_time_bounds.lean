-- Prove2me | solution 1 for MixedPB.seq_phragmen_adapted_time_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:26:31.196486+00:00
-- url     : https://prove2.me/submissions/13ae9759-8ca7-49fd-88fa-db792bd88eb1

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓ : Fin n → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (p : P) (t : ℝ)
    (ht : ∑ i ∈ supporters I p, max 0 (t - ℓ i) = I.cost p) :
    I.cost p / (supporters I p).card ≤ t ∧
    (∀ L : ℝ, (∀ i ∈ supporters I p, ℓ i ≤ L) → t ≤ L + I.cost p / (supporters I p).card) ∧
    ((∀ i ∈ supporters I p, ℓ i = 0) → t = I.cost p / (supporters I p).card) := by
  have hc := I.cost_pos p
  have hne : (supporters I p).Nonempty := by simpa [supporters] using I.support_nonempty p
  have hN : (0 : ℝ) < (supporters I p).card := by exact_mod_cast hne.card_pos
  -- each term is at most `max 0 t`
  have hle : I.cost p ≤ (supporters I p).card * max 0 t := by
    rw [← ht]
    calc ∑ i ∈ supporters I p, max 0 (t - ℓ i) ≤ ∑ _i ∈ supporters I p, max 0 t :=
          Finset.sum_le_sum fun i _ => max_le_max le_rfl (by linarith [hℓ i])
      _ = (supporters I p).card * max 0 t := by simp
  have htpos : 0 < t := by
    by_contra hneg
    rw [not_lt] at hneg
    rw [max_eq_left hneg] at hle
    linarith
  rw [max_eq_right htpos.le] at hle
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hN]; linarith
  · intro L hL
    by_contra hgt
    rw [not_le] at hgt
    have hlt : I.cost p < ∑ i ∈ supporters I p, max 0 (t - ℓ i) := by
      calc I.cost p = ∑ _i ∈ supporters I p, I.cost p / (supporters I p).card := by
            rw [Finset.sum_const, nsmul_eq_mul]; field_simp
        _ < ∑ i ∈ supporters I p, max 0 (t - ℓ i) :=
            Finset.sum_lt_sum_of_nonempty hne fun i hi =>
              lt_of_lt_of_le (by linarith [hL i hi]) (le_max_right _ _)
    linarith
  · intro h0
    have : ∑ i ∈ supporters I p, max 0 (t - ℓ i) = (supporters I p).card * t := by
      rw [Finset.sum_congr rfl fun i hi => by rw [h0 i hi, sub_zero, max_eq_right htpos.le]]
      simp
    rw [this] at ht
    field_simp; linarith
