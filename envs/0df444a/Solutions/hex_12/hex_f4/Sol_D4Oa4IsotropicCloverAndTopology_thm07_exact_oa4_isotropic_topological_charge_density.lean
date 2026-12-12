-- Prove2me | solution 1 for D4Oa4IsotropicCloverAndTopology.thm07_exact_oa4_isotropic_topological_charge_density
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:40:51.057526+00:00
-- url     : https://prove2.me/submissions/e85dafeb-1d2e-4435-8dc9-eae719dcc408

import Definitions.hex_b4.hex_6f.Def_D4Oa4IsotropicCloverAndTopology_93TV2F

set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000
open D4Oa4IsotropicCloverAndTopology

theorem solution :
    (∀ k2 p2 a : Int,
      (60 - a ^ 4 * k2 ^ 2) * (60 - a ^ 4 * p2 ^ 2) =
      3600 - 60 * a ^ 4 * (k2 ^ 2 + p2 ^ 2) + a ^ 8 * k2 ^ 2 * p2 ^ 2) ∧
    (∀ k0 k1 p2 p3 a : Int,
      (6 - a ^ 2 * (k0 ^ 2 + k1 ^ 2)) * (6 - a ^ 2 * (p2 ^ 2 + p3 ^ 2)) =
      36 - 6 * a ^ 2 * (k0 ^ 2 + k1 ^ 2 + p2 ^ 2 + p3 ^ 2) +
      a ^ 4 * (k0 ^ 2 + k1 ^ 2) * (p2 ^ 2 + p3 ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro k2 p2 a; grind
  · intro k0 k1 p2 p3 a; grind
