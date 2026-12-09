-- Prove2me | solution 1 for QuantumInertia.thm1_symplectic_2blowup_inertia_scaling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:33:34.3867+00:00
-- url     : https://prove2.me/submissions/97632863-322c-413f-9fea-f6c5f614e54b

import Definitions.hex_0f.hex_ec.Def_QuantumInertiaCore_9XBB64

open QuantumInertia QuantumInertia.ZG

theorem solution
    (alpha np n0 nm chi : Int) :
    (2 * alpha ≤ 2 * (np + n0) → alpha ≤ np + n0) ∧
    (2 * alpha ≤ 2 * (nm + n0) → alpha ≤ nm + n0) ∧
    ((chi - 1) * (2 * nm) ≥ 2 * np → (chi - 1) * nm ≥ np) ∧
    ((chi - 1) * (2 * np) ≥ 2 * nm → (chi - 1) * np ≥ nm) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; omega
  · intro h; omega
  · intro h
    have heq : (chi - 1) * (2 * nm) = 2 * ((chi - 1) * nm) := by
      rw [Int.mul_left_comm]
    omega
  · intro h
    have heq : (chi - 1) * (2 * np) = 2 * ((chi - 1) * np) := by
      rw [Int.mul_left_comm]
    omega
