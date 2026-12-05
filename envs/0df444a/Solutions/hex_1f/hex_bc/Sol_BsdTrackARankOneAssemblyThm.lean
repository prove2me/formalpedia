-- Prove2me | solution 1 for BsdTrackARankOneAssemblyThm
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T10:10:55.556284+00:00
-- url     : https://prove2.me/submissions/9b5aed4a-ccfb-47f6-b4b5-b78209eac8f1

import Mathlib

theorem solution
    (assembly_holds : Prop) (analytic_rank sha_finite_bound : ℕ)
    (hasm : assembly_holds) (hrank : analytic_rank ≤ 1)
    (hsha : 0 < sha_finite_bound) :
    assembly_holds ∧ analytic_rank ≤ 1 ∧ 0 < sha_finite_bound := by
  exact ⟨hasm, ⟨hrank, hsha⟩⟩

#print axioms solution
