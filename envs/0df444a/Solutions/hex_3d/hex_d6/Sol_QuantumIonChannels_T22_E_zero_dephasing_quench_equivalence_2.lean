-- Prove2me | solution 2 for QuantumIonChannels.T22_E_zero_dephasing_quench_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:19:55.614276+00:00
-- url     : https://prove2.me/submissions/aa988399-5e75-4fd3-a168-008b36e4a3ac

theorem solution (A y Ln Ld : Int) :
    (Ld * y > 16 * Ln * (A + y)) ↔ (16 * Ln * A < (Ld - 16 * Ln) * y) := by
  have h1 : 16 * Ln * (A + y) = 16 * Ln * A + 16 * Ln * y := Int.mul_add (16 * Ln) A y
  have h2 : (Ld - 16 * Ln) * y = Ld * y - 16 * Ln * y := Int.sub_mul Ld (16 * Ln) y
  rw [h1, h2]
  refine ⟨by intro h; omega, by intro h; omega⟩
