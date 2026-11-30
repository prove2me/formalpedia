-- Prove2me | Definitions.hex_80.hex_b6.Def_dusart_mesh_upper_group472
-- name    : dusart_mesh_upper_group472
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:53:04.595083+00:00
-- url     : https://prove2.me/theorems/80b6f99e-982f-4280-97eb-e113e4ac1c59
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_4c.hex_c6.Def_dusart_mesh_upper_group472_part00
import Definitions.hex_84.hex_94.Def_dusart_mesh_upper_group472_part01
import Definitions.hex_2f.hex_94.Def_dusart_mesh_upper_group472_part02
import Definitions.hex_27.hex_e7.Def_dusart_mesh_upper_group472_part03
import Definitions.hex_3a.hex_bd.Def_dusart_mesh_upper_group472_part04
import Definitions.hex_74.hex_c9.Def_dusart_mesh_upper_group472_part05
import Definitions.hex_74.hex_e0.Def_dusart_mesh_upper_group472_part06
import Definitions.hex_0b.hex_1f.Def_dusart_mesh_upper_group472_part07
import Definitions.hex_e7.hex_fb.Def_dusart_mesh_upper_group472_part08
import Definitions.hex_38.hex_8c.Def_dusart_mesh_upper_group472_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g472 : DusartNumeric.GenericSpec 6307569920 6324347136 6307532163252222 6324305511144393 := by
 intro S step compose
 exact (compose (g472_part0 S step @compose) (compose (g472_part1 S step @compose) (compose (g472_part2 S step @compose) (compose (g472_part3 S step @compose) (compose (g472_part4 S step @compose) (compose (g472_part5 S step @compose) (compose (g472_part6 S step @compose) (compose (g472_part7 S step @compose) (compose (g472_part8 S step @compose) (g472_part9 S step @compose))))))))))
end DusartFinitePlain


