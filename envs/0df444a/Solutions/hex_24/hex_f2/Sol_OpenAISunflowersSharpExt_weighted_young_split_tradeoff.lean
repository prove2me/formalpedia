-- Prove2me | solution 1 for OpenAISunflowersSharpExt.weighted_young_split_tradeoff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:03:18.24522+00:00
-- url     : https://prove2.me/submissions/06cae5e5-30db-4f73-93dc-31a27d7dec76

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_c5.hex_bc.Thm_OpenAISunflowersSharpExt_mul_sq_eq
import Theorems.hex_91.hex_9e.Thm_OpenAISunflowersSharpExt_sq_nonneg_int
import Theorems.hex_9c.hex_bc.Thm_OpenAISunflowersSharpExt_sq_sub_int

open OpenAISunflowersSharpExt

theorem solution (ag C0 sb sl : Int) :
    (4 * ((ag * ag) * (sb * sb)) + (C0 * C0) * (sl * sl) - 4 * (ag * sb) * (C0 * sl)
      = (2 * (ag * sb) - C0 * sl) * (2 * (ag * sb) - C0 * sl)) ∧
    (4 * (ag * sb) * (C0 * sl)
      ≤ 4 * ((ag * ag) * (sb * sb)) + (C0 * C0) * (sl * sl)) := by
  have hexp : (2 * (ag * sb) - C0 * sl) * (2 * (ag * sb) - C0 * sl)
      = 4 * ((ag * ag) * (sb * sb)) - 4 * (ag * sb) * (C0 * sl) + (C0 * C0) * (sl * sl) := by
    rw [sq_sub_int (2 * (ag * sb)) (C0 * sl), mul_sq_eq 2 (ag * sb),
        mul_sq_eq ag sb, mul_sq_eq C0 sl]
    have h4 : (2 : Int) * 2 = 4 := rfl
    have hmid : 2 * (2 * (ag * sb) * (C0 * sl)) = 4 * (ag * sb) * (C0 * sl) := by
      rw [← Int.mul_assoc 2 (2 * (ag * sb)) (C0 * sl), ← Int.mul_assoc 2 2 (ag * sb), h4]
    rw [h4, hmid]
  have hsq := sq_nonneg_int (2 * (ag * sb) - C0 * sl)
  exact ⟨by omega, by omega⟩
