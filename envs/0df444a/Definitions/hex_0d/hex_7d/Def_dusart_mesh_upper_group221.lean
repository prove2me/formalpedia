-- Prove2me | Definitions.hex_0d.hex_7d.Def_dusart_mesh_upper_group221
-- name    : dusart_mesh_upper_group221
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:00:31.959007+00:00
-- url     : https://prove2.me/theorems/0d7d519d-76f2-4f10-acfb-c9952d7faccd
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_da.hex_29.Def_dusart_mesh_upper_group221_part00
import Definitions.hex_0e.hex_9a.Def_dusart_mesh_upper_group221_part01
import Definitions.hex_ee.hex_c8.Def_dusart_mesh_upper_group221_part02
import Definitions.hex_54.hex_41.Def_dusart_mesh_upper_group221_part03
import Definitions.hex_a4.hex_da.Def_dusart_mesh_upper_group221_part04
import Definitions.hex_1d.hex_ec.Def_dusart_mesh_upper_group221_part05
import Definitions.hex_a1.hex_64.Def_dusart_mesh_upper_group221_part06
import Definitions.hex_1f.hex_5f.Def_dusart_mesh_upper_group221_part07
import Definitions.hex_e2.hex_bf.Def_dusart_mesh_upper_group221_part08
import Definitions.hex_2b.hex_87.Def_dusart_mesh_upper_group221_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g221 : DusartNumeric.GenericSpec 2096488704 2113265920 2096445430583416 2113235110363146 := by
 intro S step compose
 exact (compose (g221_part0 S step @compose) (compose (g221_part1 S step @compose) (compose (g221_part2 S step @compose) (compose (g221_part3 S step @compose) (compose (g221_part4 S step @compose) (compose (g221_part5 S step @compose) (compose (g221_part6 S step @compose) (compose (g221_part7 S step @compose) (compose (g221_part8 S step @compose) (g221_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g221


