-- Prove2me | solution 1 for QuantumInertia.thm2_connected_family_separation_and_schur
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:33:45.915384+00:00
-- url     : https://prove2.me/submissions/c88f4cdb-c533-4027-9c74-b5f637d42571

import Definitions.hex_0f.hex_ec.Def_QuantumInertiaCore_9XBB64

open QuantumInertia QuantumInertia.ZG

theorem solution (m t : Int) :
    (4 * m - 3 * m = m) ∧
    (3 * m - 2 * m = m) ∧
    (m ≥ 1 → 3 * m + 1 ≤ 2 * (2 * m)) ∧
    (m ≥ 2 → 3 * m + 1 < 2 * (2 * m)) ∧
    (m ≥ 1 → 2 * (2 * m) < 4 * m + 1) ∧
    (m ≥ 1 → t ≥ 1 → 0 < 1 + t * (2 * m - 1)) := by
  refine ⟨by omega, by omega, by intro hm; omega, by intro hm; omega, by intro hm; omega, ?_⟩
  intro hm ht
  have h1 : 1 ≤ 2 * m - 1 := by omega
  have h2 : 1 ≤ t * (2 * m - 1) := by
    have hmul := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ t)
    rw [Int.mul_one] at hmul
    omega
  omega
