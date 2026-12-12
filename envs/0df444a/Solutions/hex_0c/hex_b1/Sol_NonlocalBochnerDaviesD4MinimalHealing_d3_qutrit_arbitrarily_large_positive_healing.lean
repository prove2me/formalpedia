-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.d3_qutrit_arbitrarily_large_positive_healing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:07:30.196722+00:00
-- url     : https://prove2.me/submissions/ec1b17fa-9aad-48f8-a8a9-a643e4c82d68

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (M : Int) (hM : M > 0) :
    let alpha := M + 1
    alpha > 0 ∧ 198 * alpha > 100 * M := by
  omega
