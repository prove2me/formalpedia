-- Prove2me | Definitions.hex_8d.hex_e9.Def_dusart_mesh_upper_group474
-- name    : dusart_mesh_upper_group474
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:48:59.078987+00:00
-- url     : https://prove2.me/theorems/8de955a5-2afd-4f43-bc7a-aa315eac7f9f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_6b.hex_cb.Def_dusart_mesh_upper_group474_part00
import Definitions.hex_c3.hex_ea.Def_dusart_mesh_upper_group474_part01
import Definitions.hex_eb.hex_9c.Def_dusart_mesh_upper_group474_part02
import Definitions.hex_af.hex_03.Def_dusart_mesh_upper_group474_part03
import Definitions.hex_32.hex_51.Def_dusart_mesh_upper_group474_part04
import Definitions.hex_ce.hex_95.Def_dusart_mesh_upper_group474_part05
import Definitions.hex_40.hex_aa.Def_dusart_mesh_upper_group474_part06
import Definitions.hex_01.hex_d4.Def_dusart_mesh_upper_group474_part07
import Definitions.hex_e4.hex_60.Def_dusart_mesh_upper_group474_part08
import Definitions.hex_33.hex_6b.Def_dusart_mesh_upper_group474_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g474 : DusartNumeric.GenericSpec 6341124352 6357901568 6341072434901919 6357836448288538 := by
 intro S step compose
 exact (compose (g474_part0 S step @compose) (compose (g474_part1 S step @compose) (compose (g474_part2 S step @compose) (compose (g474_part3 S step @compose) (compose (g474_part4 S step @compose) (compose (g474_part5 S step @compose) (compose (g474_part6 S step @compose) (compose (g474_part7 S step @compose) (compose (g474_part8 S step @compose) (g474_part9 S step @compose))))))))))
end DusartFinitePlain


