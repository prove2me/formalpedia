-- Prove2me | Definitions.hex_4f.hex_71.Def_dusart_mesh_upper_group617
-- name    : dusart_mesh_upper_group617
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:04:51.980984+00:00
-- url     : https://prove2.me/theorems/4f71321b-0134-4e50-934b-173fda60178d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_3d.hex_56.Def_dusart_mesh_upper_group617_part00
import Definitions.hex_43.hex_6f.Def_dusart_mesh_upper_group617_part01
import Definitions.hex_74.hex_19.Def_dusart_mesh_upper_group617_part02
import Definitions.hex_39.hex_9e.Def_dusart_mesh_upper_group617_part03
import Definitions.hex_d5.hex_10.Def_dusart_mesh_upper_group617_part04
import Definitions.hex_50.hex_1a.Def_dusart_mesh_upper_group617_part05
import Definitions.hex_04.hex_3f.Def_dusart_mesh_upper_group617_part06
import Definitions.hex_bc.hex_cc.Def_dusart_mesh_upper_group617_part07
import Definitions.hex_79.hex_74.Def_dusart_mesh_upper_group617_part08
import Definitions.hex_c7.hex_87.Def_dusart_mesh_upper_group617_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g617 : DusartNumeric.GenericSpec 8740266240 8757043456 8740193251972121 8756960169768963 := by
 intro S step compose
 exact (compose (g617_part0 S step @compose) (compose (g617_part1 S step @compose) (compose (g617_part2 S step @compose) (compose (g617_part3 S step @compose) (compose (g617_part4 S step @compose) (compose (g617_part5 S step @compose) (compose (g617_part6 S step @compose) (compose (g617_part7 S step @compose) (compose (g617_part8 S step @compose) (g617_part9 S step @compose))))))))))
end DusartFinitePlain


