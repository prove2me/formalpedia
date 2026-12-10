-- Prove2me | solution 1 for QuantumImmunology.T02_antigen_trace_preservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:24:02.546746+00:00
-- url     : https://prove2.me/submissions/721d01c3-7971-41be-8ae1-8e9c6befcdaa

theorem solution (beta aff tr_sig : Int) (h : tr_sig = 1) :
    -(beta * aff) + beta * aff * tr_sig = 0 := by
  rw [h, Int.mul_one]
  omega
