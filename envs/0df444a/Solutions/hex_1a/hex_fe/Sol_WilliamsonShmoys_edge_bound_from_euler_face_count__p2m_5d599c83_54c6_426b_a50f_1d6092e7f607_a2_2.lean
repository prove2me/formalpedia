-- Prove2me | solution 2 for WilliamsonShmoys.edge_bound_from_euler_face_count__p2m_5d599c83_54c6_426b_a50f_1d6092e7f607_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:21:15.884821+00:00
-- url     : https://prove2.me/submissions/2aa00709-1782-4f4c-98b6-f4dd8ca25f67

import Mathlib
theorem solution {V : Type} [Fintype V] (H : SimpleGraph V) (hV : 3 ≤ Fintype.card V) (hData : ∃ f : Nat, Fintype.card V + f = H.edgeSet.ncard + 2 ∧ 3 * f ≤ 2 * H.edgeSet.ncard) : H.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by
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
