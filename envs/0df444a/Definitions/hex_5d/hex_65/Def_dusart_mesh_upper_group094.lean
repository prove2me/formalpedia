-- Prove2me | Definitions.hex_5d.hex_65.Def_dusart_mesh_upper_group094
-- name    : dusart_mesh_upper_group094
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:54:42.935393+00:00
-- url     : https://prove2.me/theorems/5d6582fa-2b26-40e1-af30-0173e8d5be31
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_2a.hex_cd.Def_dusart_mesh_upper_group094_part00
import Definitions.hex_f1.hex_f1.Def_dusart_mesh_upper_group094_part01
import Definitions.hex_99.hex_55.Def_dusart_mesh_upper_group094_part02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g94 : DusartNumeric.GenericSpec 393601280 397795584 393583985566110 397777292601651 := by
 intro S step compose
 exact (compose (g94_part0 S step @compose) (compose (g94_part1 S step @compose) (g94_part2 S step @compose)))
end DusartFinitePlain
#print axioms DusartFinitePlain.g94


