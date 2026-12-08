-- Prove2me | solution 2 for WilliamsonShmoys.face_inequality_edge_bound_ac816c5dcb924d25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:17:01.300811+00:00
-- url     : https://prove2.me/submissions/291f4615-a5a9-44f3-a74c-1f8bb95735c5

import Mathlib

set_option autoImplicit false
theorem solution {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (f : Nat)
    (hEuler : Fintype.card V + f = H.edgeSet.ncard + 2)
    (hFaces : 3 * f ≤ 2 * H.edgeSet.ncard) :
    H.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
