-- Prove2me | solution 2 for gpy_tupleProdCount_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:10.445532+00:00
-- url     : https://prove2.me/submissions/fb88b625-429d-4ec9-875c-6e243d2e0b88

import Mathlib
open Classical
theorem solution (k : ℕ) : ((Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc 1 (0))).filter (fun t => ∏ i, t i = (0))).card = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
