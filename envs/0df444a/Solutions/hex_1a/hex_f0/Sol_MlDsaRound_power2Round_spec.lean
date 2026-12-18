-- Prove2me | solution 1 for MlDsaRound.power2Round_spec
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T00:34:12.585831+00:00
-- url     : https://prove2.me/submissions/911aeaa0-f4d0-48c4-91b6-ca82bdf8e60f

import Mathlib
import Definitions.hex_82.hex_ea.Def_MlDsaRound


private theorem modPM_spec (g : ℕ) (hg : 0 < g) (m : ℤ) :
    ((2 * g : ℕ) : ℤ) ∣ (m - MlDsaRound.modPM m (2 * g)) ∧
    -(g : ℤ) < MlDsaRound.modPM m (2 * g) ∧ MlDsaRound.modPM m (2 * g) ≤ (g : ℤ) := by
  have hpos : (0 : ℤ) < ((2 * g : ℕ) : ℤ) := by push_cast; omega
  have h0 := Int.emod_nonneg m hpos.ne'
  have h1 := Int.emod_lt_of_pos m hpos
  have hdiv : ((2 * g : ℕ) : ℤ) ∣ (m - m % ((2 * g : ℕ) : ℤ)) := by
    have := Int.emod_def m ((2 * g : ℕ) : ℤ)
    exact ⟨m / ((2 * g : ℕ) : ℤ), by rw [Int.emod_def]; ring⟩
  have hhalf : (2 * g) / 2 = g := by omega
  unfold MlDsaRound.modPM
  rw [hhalf]
  push_cast at *
  split_ifs with h
  · exact ⟨hdiv, by omega, h⟩
  · refine ⟨?_, by omega, by omega⟩
    have : m - (m % (2 * (g : ℤ)) - 2 * (g : ℤ)) = (m - m % (2 * (g : ℤ))) + 2 * (g : ℤ) := by ring
    rw [this]
    exact dvd_add hdiv dvd_rfl


theorem solution (q d : ℕ) (hq : 0 < q) (hd : 0 < d) (r : ℤ) :
    (MlDsaRound.power2Round q d r).1 * 2 ^ d + (MlDsaRound.power2Round q d r).2 = r % (q : ℤ) ∧
    -(2 : ℤ) ^ (d - 1) < (MlDsaRound.power2Round q d r).2 ∧
    (MlDsaRound.power2Round q d r).2 ≤ (2 : ℤ) ^ (d - 1) := by
  have hg : 0 < 2 ^ (d - 1) := by positivity
  obtain ⟨⟨t, ht⟩, lo, hi⟩ := modPM_spec (2 ^ (d - 1)) hg (r % (q : ℤ))
  have h2 : (2 : ℕ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2z : (2 : ℤ) ^ d = 2 * 2 ^ (d - 1) := by exact_mod_cast h2
  unfold MlDsaRound.power2Round
  simp only []
  rw [h2]
  push_cast at ht lo hi ⊢
  rw [ht, h2z, Int.mul_ediv_cancel_left _ (by positivity)]
  refine ⟨by linarith, lo, hi⟩
