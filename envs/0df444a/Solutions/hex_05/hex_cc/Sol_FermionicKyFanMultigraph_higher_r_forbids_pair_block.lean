-- Prove2me | solution 1 for FermionicKyFanMultigraph.higher_r_forbids_pair_block
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:37:55.58671+00:00
-- url     : https://prove2.me/submissions/14103a7a-bb9c-4f5e-849e-8f3d91d8dc7e

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (r : Int) (hr : 3 ≤ r) :
    ¬ (r ∣ (2 : Int)) := by
  intro hdiv
  rcases hdiv with ⟨q, hq⟩
  have h1 : q ≤ 0 ∨ 1 ≤ q := by omega
  rcases h1 with hq0 | hq1
  · have h2 : r * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq0
    omega
  · have h2 : r * 1 ≤ r * q := Int.mul_le_mul_of_nonneg_left hq1 (by omega)
    omega
