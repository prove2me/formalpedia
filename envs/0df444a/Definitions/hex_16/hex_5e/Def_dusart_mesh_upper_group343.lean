-- Prove2me | Definitions.hex_16.hex_5e.Def_dusart_mesh_upper_group343
-- name    : dusart_mesh_upper_group343
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:30:55.634268+00:00
-- url     : https://prove2.me/theorems/165e549c-d5ec-4852-812f-3924edd329e7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_a2.hex_4a.Def_dusart_mesh_upper_group343_part00
import Definitions.hex_61.hex_14.Def_dusart_mesh_upper_group343_part01
import Definitions.hex_14.hex_50.Def_dusart_mesh_upper_group343_part02
import Definitions.hex_bd.hex_59.Def_dusart_mesh_upper_group343_part03
import Definitions.hex_f0.hex_eb.Def_dusart_mesh_upper_group343_part04
import Definitions.hex_aa.hex_8e.Def_dusart_mesh_upper_group343_part05
import Definitions.hex_2a.hex_ca.Def_dusart_mesh_upper_group343_part06
import Definitions.hex_43.hex_20.Def_dusart_mesh_upper_group343_part07
import Definitions.hex_f3.hex_7a.Def_dusart_mesh_upper_group343_part08
import Definitions.hex_a4.hex_3a.Def_dusart_mesh_upper_group343_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g343 : DusartNumeric.GenericSpec 4143309056 4160086272 4143248562823574 4160027440691635 := by
 intro S step compose
 exact (compose (g343_part0 S step @compose) (compose (g343_part1 S step @compose) (compose (g343_part2 S step @compose) (compose (g343_part3 S step @compose) (compose (g343_part4 S step @compose) (compose (g343_part5 S step @compose) (compose (g343_part6 S step @compose) (compose (g343_part7 S step @compose) (compose (g343_part8 S step @compose) (g343_part9 S step @compose))))))))))
end DusartFinitePlain


