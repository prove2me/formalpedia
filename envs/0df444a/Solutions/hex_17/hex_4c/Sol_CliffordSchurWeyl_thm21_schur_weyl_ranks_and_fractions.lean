-- Prove2me | solution 1 for CliffordSchurWeyl.thm21_schur_weyl_ranks_and_fractions
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:32:39.780079+00:00
-- url     : https://prove2.me/submissions/dc7d3358-93dc-4da3-ab6c-491d969fffbc

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution (d : Int) :
    (4 * (d * (d + 1) * (d + 2) * (d + 3)) = (d * (d + 3)) * (4 * (d + 1) * (d + 2))) ∧
    (4 * (d * d * (d * d - 1)) = (d * d) * (4 * (d * d - 1))) ∧
    (4 * (d * (d - 1) * (d - 2) * (d - 3)) = (d * (d - 3)) * (4 * (d - 1) * (d - 2))) := by
  exact ⟨by ac_rfl, by ac_rfl, by ac_rfl⟩
