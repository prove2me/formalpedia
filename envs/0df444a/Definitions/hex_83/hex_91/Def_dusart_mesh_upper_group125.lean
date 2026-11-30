-- Prove2me | Definitions.hex_83.hex_91.Def_dusart_mesh_upper_group125
-- name    : dusart_mesh_upper_group125
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:54:15.102562+00:00
-- url     : https://prove2.me/theorems/83911b7f-57e2-4cca-a76f-4e4333562786
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_3e.hex_e1.Def_dusart_mesh_upper_group125_part00
import Definitions.hex_22.hex_ec.Def_dusart_mesh_upper_group125_part01
import Definitions.hex_77.hex_69.Def_dusart_mesh_upper_group125_part02
import Definitions.hex_4d.hex_5c.Def_dusart_mesh_upper_group125_part03
import Definitions.hex_f8.hex_5f.Def_dusart_mesh_upper_group125_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g125 : DusartNumeric.GenericSpec 645259520 653648128 645232674583430 653626666452907 := by
 intro S step compose
 exact (compose (g125_part0 S step @compose) (compose (g125_part1 S step @compose) (compose (g125_part2 S step @compose) (compose (g125_part3 S step @compose) (g125_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g125


