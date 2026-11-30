-- Prove2me | Definitions.hex_be.hex_45.Def_dusart_mesh_upper_group330
-- name    : dusart_mesh_upper_group330
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:27:40.174368+00:00
-- url     : https://prove2.me/theorems/be457712-28bd-4cea-9abc-07997a65a1dc
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_2e.hex_64.Def_dusart_mesh_upper_group330_part00
import Definitions.hex_a5.hex_38.Def_dusart_mesh_upper_group330_part01
import Definitions.hex_36.hex_6c.Def_dusart_mesh_upper_group330_part02
import Definitions.hex_15.hex_d3.Def_dusart_mesh_upper_group330_part03
import Definitions.hex_f2.hex_46.Def_dusart_mesh_upper_group330_part04
import Definitions.hex_92.hex_66.Def_dusart_mesh_upper_group330_part05
import Definitions.hex_b2.hex_1f.Def_dusart_mesh_upper_group330_part06
import Definitions.hex_04.hex_c2.Def_dusart_mesh_upper_group330_part07
import Definitions.hex_de.hex_e2.Def_dusart_mesh_upper_group330_part08
import Definitions.hex_bd.hex_de.Def_dusart_mesh_upper_group330_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g330 : DusartNumeric.GenericSpec 3925205248 3941982464 3925154012000257 3941934888699100 := by
 intro S step compose
 exact (compose (g330_part0 S step @compose) (compose (g330_part1 S step @compose) (compose (g330_part2 S step @compose) (compose (g330_part3 S step @compose) (compose (g330_part4 S step @compose) (compose (g330_part5 S step @compose) (compose (g330_part6 S step @compose) (compose (g330_part7 S step @compose) (compose (g330_part8 S step @compose) (g330_part9 S step @compose))))))))))
end DusartFinitePlain


