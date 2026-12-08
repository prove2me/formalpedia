-- Prove2me | solution 2 for WilliamsonShmoys.face_data_edge_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:20:38.686583+00:00
-- url     : https://prove2.me/submissions/efa44207-6fdb-472a-9e17-5ebe0df0ea6d

import Mathlib

set_option autoImplicit false
theorem solution {V : Type} [Fintype V]
    (J : SimpleGraph V)
    (hData : ∃ F : ℕ, Fintype.card V + F = J.edgeSet.ncard + 2 ∧
      3 * F <= 2 * J.edgeSet.ncard) :
    J.edgeSet.ncard + 6 <= 3 * Fintype.card V := by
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
