-- Prove2me | solution 2 for FermionicKyFanMultigraph.regime3_a3_holds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:42:35.383763+00:00
-- url     : https://prove2.me/submissions/bcb5b5a3-498d-4b5c-8124-335384fc9632

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD
import Theorems.hex_8e.hex_5f.Thm_FermionicKyFanMultigraph_int_sq_nonneg

open FermionicKyFanMultigraph

theorem solution (r : Int) (hr : 2 ≤ r) :
    0 < 3 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1) := by
  have hid : 3 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1)
      = r * r + 18 * r + 5 := by grind
  rw [hid]
  have hsq : 0 ≤ r * r := int_sq_nonneg r
  omega
