-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.affine_good_pair_iteration_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:17:32.991513+00:00
-- url     : https://prove2.me/submissions/5fc15a82-4754-4e12-b40a-10b1fcf30105

import Theorems.hex_9c.hex_9d.Thm_StudentTeacher976_Adaptivity_deficit_affine_iteration_bound

set_option autoImplicit false

section
open StudentTeacher976.Adaptivity
theorem solution (n k : ℕ) (hk : 0 < k) (N : ℕ → ℕ)
    (hN : N 0 ≤ 2 ^ n)
    (hstep : ∀ t, k * N (t + 1) ≤ (k - 1) * N t + (k - 1)) :
    N (k * (n + 1)) < k := by
  have h := deficit_affine_iteration_bound n k 1 (k-1) hk (by omega) (by omega) N hN
    (by intro t;simpa using hstep t)
  have he : k-1+1=k := Nat.sub_add_cancel hk
  have h' : N (k*(n+1))≤k-1 := by simpa [he] using h
  omega
end
