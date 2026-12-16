-- Prove2me | solution 1 for Sublemma.NumberTheory.divisor_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T16:06:58.665116+00:00
-- url     : https://prove2.me/submissions/906feb53-2bd4-4a40-812d-c63d110aa6f4

import Mathlib.NumberTheory.Divisors

theorem solution {M d : ℕ} (hd : d ∈ M.divisors.erase 1) : d ∣ M :=
  Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd).2
