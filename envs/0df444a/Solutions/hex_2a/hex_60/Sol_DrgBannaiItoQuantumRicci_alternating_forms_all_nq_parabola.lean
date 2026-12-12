-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.alternating_forms_all_nq_parabola
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:05:07.225589+00:00
-- url     : https://prove2.me/submissions/fc8ba3bb-28d3-46be-8759-c74601bc8c9f

import Mathlib

theorem solution (q X : Int) (hq : q ≥ 2) (hX : X ≥ q * q) :
    let k_num := (q * q * X - 1) * (q * X - 1)
    let a1 := q * X * (q + 1) - q * q - 2
    let c2 := q * q * (q * q + 1)
    (2 * c2 - 4) * k_num > a1 * a1 * (q * q - 1) := by
  intro k_num a1 c2
  simp only [k_num, a1, c2]
  obtain ⟨p, hp, rfl⟩ : ∃ p, 0 ≤ p ∧ q = p + 2 := ⟨q - 2, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ X = (p+2)*(p+2) + t := ⟨X - (p+2)*(p+2), by linarith, by ring⟩
  rw [gt_iff_lt, ← sub_pos]
  ring_nf
  positivity
