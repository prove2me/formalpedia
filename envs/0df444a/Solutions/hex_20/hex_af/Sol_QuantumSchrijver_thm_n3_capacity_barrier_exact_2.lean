-- Prove2me | solution 2 for QuantumSchrijver.thm_n3_capacity_barrier_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:47:38.117324+00:00
-- url     : https://prove2.me/submissions/97cb9663-18db-46a9-8074-2add9e385582

theorem solution :
    (1 : Int) * 5 * 5 = 25 ∧ (2 : Int) * 4 * 4 = 32 ∧ (25 : Int) < 32 ∧
    (4 : Int) * 4 < 7 * 3 ∧ (7 : Int) < 2 * 4 := by
  decide
