-- Prove2me | Definitions.hex_07.hex_fa.Def_dusart_mesh_upper_group455
-- name    : dusart_mesh_upper_group455
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:46:59.933983+00:00
-- url     : https://prove2.me/theorems/07fa2a4a-ea20-46c9-80a6-69ce05ff4a47
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_3e.hex_1b.Def_dusart_mesh_upper_group455_part00
import Definitions.hex_77.hex_e5.Def_dusart_mesh_upper_group455_part01
import Definitions.hex_be.hex_16.Def_dusart_mesh_upper_group455_part02
import Definitions.hex_e3.hex_ea.Def_dusart_mesh_upper_group455_part03
import Definitions.hex_dd.hex_f5.Def_dusart_mesh_upper_group455_part04
import Definitions.hex_5c.hex_89.Def_dusart_mesh_upper_group455_part05
import Definitions.hex_94.hex_e5.Def_dusart_mesh_upper_group455_part06
import Definitions.hex_a4.hex_e2.Def_dusart_mesh_upper_group455_part07
import Definitions.hex_0e.hex_d3.Def_dusart_mesh_upper_group455_part08
import Definitions.hex_21.hex_e2.Def_dusart_mesh_upper_group455_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g455 : DusartNumeric.GenericSpec 6022357248 6039134464 6022288800016644 6039059307423534 := by
 intro S step compose
 exact (compose (g455_part0 S step @compose) (compose (g455_part1 S step @compose) (compose (g455_part2 S step @compose) (compose (g455_part3 S step @compose) (compose (g455_part4 S step @compose) (compose (g455_part5 S step @compose) (compose (g455_part6 S step @compose) (compose (g455_part7 S step @compose) (compose (g455_part8 S step @compose) (g455_part9 S step @compose))))))))))
end DusartFinitePlain


