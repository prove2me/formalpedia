-- Prove2me | Definitions.hex_81.hex_bc.Def_dusart_mesh_upper_group105
-- name    : dusart_mesh_upper_group105
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:53:11.832169+00:00
-- url     : https://prove2.me/theorems/81bc9aa3-8f0e-417a-93a4-960bf1d19010
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_19.hex_48.Def_dusart_mesh_upper_group105_part00
import Definitions.hex_46.hex_8d.Def_dusart_mesh_upper_group105_part01
import Definitions.hex_4f.hex_4e.Def_dusart_mesh_upper_group105_part02
import Definitions.hex_c3.hex_15.Def_dusart_mesh_upper_group105_part03
import Definitions.hex_67.hex_97.Def_dusart_mesh_upper_group105_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g105 : DusartNumeric.GenericSpec 477487360 485875968 477468388845449 485863032647310 := by
 intro S step compose
 exact (compose (g105_part0 S step @compose) (compose (g105_part1 S step @compose) (compose (g105_part2 S step @compose) (compose (g105_part3 S step @compose) (g105_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g105


