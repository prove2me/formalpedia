-- Prove2me | Definitions.hex_b2.hex_6f.Def_dusart_mesh_upper_group477
-- name    : dusart_mesh_upper_group477
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:54:25.47156+00:00
-- url     : https://prove2.me/theorems/b26ffdca-aede-423d-8404-5dbaefe18954
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_42.hex_c9.Def_dusart_mesh_upper_group477_part00
import Definitions.hex_4a.hex_5d.Def_dusart_mesh_upper_group477_part01
import Definitions.hex_a1.hex_83.Def_dusart_mesh_upper_group477_part02
import Definitions.hex_1b.hex_5c.Def_dusart_mesh_upper_group477_part03
import Definitions.hex_12.hex_c6.Def_dusart_mesh_upper_group477_part04
import Definitions.hex_86.hex_bf.Def_dusart_mesh_upper_group477_part05
import Definitions.hex_97.hex_22.Def_dusart_mesh_upper_group477_part06
import Definitions.hex_36.hex_62.Def_dusart_mesh_upper_group477_part07
import Definitions.hex_5c.hex_ae.Def_dusart_mesh_upper_group477_part08
import Definitions.hex_71.hex_5d.Def_dusart_mesh_upper_group477_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g477 : DusartNumeric.GenericSpec 6391456000 6408233216 6391395860310568 6408166619468665 := by
 intro S step compose
 exact (compose (g477_part0 S step @compose) (compose (g477_part1 S step @compose) (compose (g477_part2 S step @compose) (compose (g477_part3 S step @compose) (compose (g477_part4 S step @compose) (compose (g477_part5 S step @compose) (compose (g477_part6 S step @compose) (compose (g477_part7 S step @compose) (compose (g477_part8 S step @compose) (g477_part9 S step @compose))))))))))
end DusartFinitePlain


