-- Prove2me | solution 1 for LineSubdivisionCore.l_line_kn_odd_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:46:46.805573+00:00
-- url     : https://prove2.me/submissions/07129052-3eee-4e0e-af2c-73dabcdccf14

theorem solution (k : Nat) :
    4 ∣ (2 * (2 * k)) := by
  refine ⟨k, ?_⟩
  omega
