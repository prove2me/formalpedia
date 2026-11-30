-- Prove2me | Definitions.hex_44.hex_64.Def_dusart_mesh_upper_group234
-- name    : dusart_mesh_upper_group234
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:00:15.377989+00:00
-- url     : https://prove2.me/theorems/4464d29d-f06f-4d0c-b61c-a7251520935f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_fa.hex_84.Def_dusart_mesh_upper_group234_part00
import Definitions.hex_9d.hex_98.Def_dusart_mesh_upper_group234_part01
import Definitions.hex_7a.hex_c5.Def_dusart_mesh_upper_group234_part02
import Definitions.hex_49.hex_70.Def_dusart_mesh_upper_group234_part03
import Definitions.hex_c4.hex_46.Def_dusart_mesh_upper_group234_part04
import Definitions.hex_8f.hex_41.Def_dusart_mesh_upper_group234_part05
import Definitions.hex_d8.hex_e3.Def_dusart_mesh_upper_group234_part06
import Definitions.hex_96.hex_ee.Def_dusart_mesh_upper_group234_part07
import Definitions.hex_64.hex_63.Def_dusart_mesh_upper_group234_part08
import Definitions.hex_63.hex_d1.Def_dusart_mesh_upper_group234_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g234 : DusartNumeric.GenericSpec 2314592512 2331369728 2314565873828476 2331331302464885 := by
 intro S step compose
 exact (compose (g234_part0 S step @compose) (compose (g234_part1 S step @compose) (compose (g234_part2 S step @compose) (compose (g234_part3 S step @compose) (compose (g234_part4 S step @compose) (compose (g234_part5 S step @compose) (compose (g234_part6 S step @compose) (compose (g234_part7 S step @compose) (compose (g234_part8 S step @compose) (g234_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g234


