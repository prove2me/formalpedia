-- Prove2me | Definitions.hex_b7.hex_89.Def_dusart_mesh_upper_group118
-- name    : dusart_mesh_upper_group118
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:55:00.79745+00:00
-- url     : https://prove2.me/theorems/b789b758-fa37-4606-9e88-2528758f671d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_2f.hex_85.Def_dusart_mesh_upper_group118_part00
import Definitions.hex_c1.hex_62.Def_dusart_mesh_upper_group118_part01
import Definitions.hex_f7.hex_23.Def_dusart_mesh_upper_group118_part02
import Definitions.hex_63.hex_dd.Def_dusart_mesh_upper_group118_part03
import Definitions.hex_61.hex_e7.Def_dusart_mesh_upper_group118_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g118 : DusartNumeric.GenericSpec 586539264 594927872 586512061945941 594906541143356 := by
 intro S step compose
 exact (compose (g118_part0 S step @compose) (compose (g118_part1 S step @compose) (compose (g118_part2 S step @compose) (compose (g118_part3 S step @compose) (g118_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g118


