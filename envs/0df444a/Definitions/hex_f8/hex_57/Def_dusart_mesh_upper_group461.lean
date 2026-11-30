-- Prove2me | Definitions.hex_f8.hex_57.Def_dusart_mesh_upper_group461
-- name    : dusart_mesh_upper_group461
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:48:46.84843+00:00
-- url     : https://prove2.me/theorems/f8575d35-a925-4146-897f-b490a634d5e9
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_7c.hex_77.Def_dusart_mesh_upper_group461_part00
import Definitions.hex_6b.hex_f3.Def_dusart_mesh_upper_group461_part01
import Definitions.hex_7b.hex_0a.Def_dusart_mesh_upper_group461_part02
import Definitions.hex_1c.hex_75.Def_dusart_mesh_upper_group461_part03
import Definitions.hex_bb.hex_49.Def_dusart_mesh_upper_group461_part04
import Definitions.hex_40.hex_0e.Def_dusart_mesh_upper_group461_part05
import Definitions.hex_60.hex_32.Def_dusart_mesh_upper_group461_part06
import Definitions.hex_60.hex_ee.Def_dusart_mesh_upper_group461_part07
import Definitions.hex_cb.hex_92.Def_dusart_mesh_upper_group461_part08
import Definitions.hex_0e.hex_55.Def_dusart_mesh_upper_group461_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g461 : DusartNumeric.GenericSpec 6123020544 6139797760 6122943390771179 6139742675747111 := by
 intro S step compose
 exact (compose (g461_part0 S step @compose) (compose (g461_part1 S step @compose) (compose (g461_part2 S step @compose) (compose (g461_part3 S step @compose) (compose (g461_part4 S step @compose) (compose (g461_part5 S step @compose) (compose (g461_part6 S step @compose) (compose (g461_part7 S step @compose) (compose (g461_part8 S step @compose) (g461_part9 S step @compose))))))))))
end DusartFinitePlain


