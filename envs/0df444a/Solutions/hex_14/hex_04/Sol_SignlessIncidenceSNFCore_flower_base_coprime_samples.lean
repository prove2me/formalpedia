-- Prove2me | solution 1 for SignlessIncidenceSNFCore.flower_base_coprime_samples
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:07:36.701609+00:00
-- url     : https://prove2.me/submissions/4024104a-c826-4209-9729-d90eb97f0e60

theorem solution :
    Nat.gcd 2 3 = 1 ∧ Nat.gcd 2 5 = 1 ∧ Nat.gcd 4 3 = 1 ∧ Nat.gcd 4 5 = 1 := by
  decide
