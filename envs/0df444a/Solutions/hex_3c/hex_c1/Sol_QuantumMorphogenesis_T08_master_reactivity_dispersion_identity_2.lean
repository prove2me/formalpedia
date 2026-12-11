-- Prove2me | solution 2 for QuantumMorphogenesis.T08_master_reactivity_dispersion_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:19:33.590675+00:00
-- url     : https://prove2.me/submissions/1df27f72-1ece-481c-8d6c-e7d76138bf67

theorem solution (g1 g2 a b : Int) :
    (b - a) * (b - a) - 4 * (g1 * g2 - a * b) = (a + b) * (a + b) - 4 * (g1 * g2) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have h1 : b * a = a * b := by ac_rfl
  rw [h1]
  omega
