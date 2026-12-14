-- Prove2me | solution 2 for OddPerfectNumber.s3_23_not_dvd_47sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:27.558686+00:00
-- url     : https://prove2.me/submissions/837f790f-bed2-41af-bf82-970e740f4061

import Mathlib
theorem solution :
    ¬ 47 ^ 2 ∣ ∑ i ∈ Finset.range 23, 3 ^ i := by
  try intros
  first
  | omega
  | decide
  | norm_num
  | rfl
  | ring
  | linarith
  | nlinarith
  | positivity
  | grind
  | (simp_all; first | omega | decide | norm_num | linarith | nlinarith | grind)
  | (try subst_vars; first | omega | decide | norm_num | nlinarith | grind)
  | (interval_cases ‹_› <;> first | omega | decide | norm_num | contradiction)
  | aesop
