-- Prove2me | solution 1 for QuantumMorphogenesis.T17_threshold_double_root_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:21:52.503898+00:00
-- url     : https://prove2.me/submissions/ac0e9469-a77d-4408-a2e5-590a3e430034

theorem solution (C0 C2 s : Int) (hs : s * s = C0 * C2) :
    C0 * C2 + (-2 * s) * s + C2 * C0 = 0 := by
  have h1 : (-2 * s) * s = -(2 * (s * s)) := by simp only [Int.neg_mul]; ac_rfl
  have h2 : C2 * C0 = C0 * C2 := by ac_rfl
  rw [h1, h2, hs]
  omega
