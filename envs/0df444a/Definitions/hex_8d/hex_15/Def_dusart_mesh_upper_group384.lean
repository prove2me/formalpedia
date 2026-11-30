-- Prove2me | Definitions.hex_8d.hex_15.Def_dusart_mesh_upper_group384
-- name    : dusart_mesh_upper_group384
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:37:50.924907+00:00
-- url     : https://prove2.me/theorems/8d155cc8-c411-48c7-b588-de63b2353a33
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c2.hex_d4.Def_dusart_mesh_upper_group384_part00
import Definitions.hex_6f.hex_d0.Def_dusart_mesh_upper_group384_part01
import Definitions.hex_ff.hex_bd.Def_dusart_mesh_upper_group384_part02
import Definitions.hex_58.hex_c4.Def_dusart_mesh_upper_group384_part03
import Definitions.hex_4f.hex_0b.Def_dusart_mesh_upper_group384_part04
import Definitions.hex_3b.hex_6f.Def_dusart_mesh_upper_group384_part05
import Definitions.hex_5d.hex_44.Def_dusart_mesh_upper_group384_part06
import Definitions.hex_b8.hex_7f.Def_dusart_mesh_upper_group384_part07
import Definitions.hex_bb.hex_a3.Def_dusart_mesh_upper_group384_part08
import Definitions.hex_e8.hex_ff.Def_dusart_mesh_upper_group384_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g384 : DusartNumeric.GenericSpec 4831174912 4847952128 4831110639262732 4847887387032017 := by
 intro S step compose
 exact (compose (g384_part0 S step @compose) (compose (g384_part1 S step @compose) (compose (g384_part2 S step @compose) (compose (g384_part3 S step @compose) (compose (g384_part4 S step @compose) (compose (g384_part5 S step @compose) (compose (g384_part6 S step @compose) (compose (g384_part7 S step @compose) (compose (g384_part8 S step @compose) (g384_part9 S step @compose))))))))))
end DusartFinitePlain


