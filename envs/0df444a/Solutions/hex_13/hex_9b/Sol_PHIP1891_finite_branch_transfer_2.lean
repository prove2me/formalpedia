-- Prove2me | solution 2 for PHIP1891.finite_branch_transfer
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:20:44.333878+00:00
-- url     : https://prove2.me/submissions/2201f0e8-e9fc-4542-8c94-8ab9cfba0565

import Mathlib
open MeasureTheory Set
theorem solution {X : Type*} (approx : ℕ → X)
    (value : X → ℝ) (v : ℝ) (finiteDefect : X → Prop)
    (finiteApprox : ∀ R, finiteDefect (approx R))
    (stableNegative : v < 0 → ∃ R, value (approx R) < 0)
    (branch2 : ∀ z, finiteDefect z → ¬ value z < 0) :
    0 ≤ v := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
