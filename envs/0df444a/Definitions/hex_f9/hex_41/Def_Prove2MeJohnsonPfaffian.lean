-- Prove2me | Definitions.hex_f9.hex_41.Def_Prove2MeJohnsonPfaffian
-- name    : Prove2MeJohnsonPfaffian
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:16.60373+00:00
-- url     : https://prove2.me/theorems/f94160ad-3326-505e-876d-9db485732189
-- title:
--   Johnson’s matching bound for log-convex Pfaffian kernels — definitions
-- statement:
--   The skew kernel uses f of the positive node difference above the diagonal and its negative transpose below. The Pfaffian uses the signed sum over permutations paired at consecutive positions, divided by 2 to the number of pairs times its factorial.
-- source:
--   William Johnson, Pfaffian Positivity for Convex Kernels and Optimal Matching Bounds, Conjecture 7.1, https://arxiv.org/pdf/2610.24371v1#page=14

import Mathlib

namespace Prove2MeJohnsonPfaffian

noncomputable def kernel {m : ℕ} (x : Fin (2*m) → ℝ) (f : ℝ → ℝ) :
    Matrix (Fin (2*m)) (Fin (2*m)) ℝ :=
  fun i j => if i < j then f (x j-x i) else if j < i then -f (x i-x j) else 0

noncomputable def pfaffian {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin (2*m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ i : Fin m, A (σ ⟨2*i.val, by omega⟩) (σ ⟨2*i.val+1, by omega⟩)) /
    ((2 : ℝ)^m * m.factorial)

end Prove2MeJohnsonPfaffian


