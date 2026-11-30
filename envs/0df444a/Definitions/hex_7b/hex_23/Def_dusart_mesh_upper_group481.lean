-- Prove2me | Definitions.hex_7b.hex_23.Def_dusart_mesh_upper_group481
-- name    : dusart_mesh_upper_group481
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:56:08.285002+00:00
-- url     : https://prove2.me/theorems/7b23920d-e9e6-4012-8583-4f09e23de6ba
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_86.hex_31.Def_dusart_mesh_upper_group481_part00
import Definitions.hex_af.hex_1d.Def_dusart_mesh_upper_group481_part01
import Definitions.hex_a1.hex_2b.Def_dusart_mesh_upper_group481_part02
import Definitions.hex_7a.hex_b3.Def_dusart_mesh_upper_group481_part03
import Definitions.hex_54.hex_1b.Def_dusart_mesh_upper_group481_part04
import Definitions.hex_8a.hex_aa.Def_dusart_mesh_upper_group481_part05
import Definitions.hex_8a.hex_8a.Def_dusart_mesh_upper_group481_part06
import Definitions.hex_2f.hex_bd.Def_dusart_mesh_upper_group481_part07
import Definitions.hex_90.hex_34.Def_dusart_mesh_upper_group481_part08
import Definitions.hex_c8.hex_23.Def_dusart_mesh_upper_group481_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g481 : DusartNumeric.GenericSpec 6458564864 6475342080 6458465810877130 6475245243018944 := by
 intro S step compose
 exact (compose (g481_part0 S step @compose) (compose (g481_part1 S step @compose) (compose (g481_part2 S step @compose) (compose (g481_part3 S step @compose) (compose (g481_part4 S step @compose) (compose (g481_part5 S step @compose) (compose (g481_part6 S step @compose) (compose (g481_part7 S step @compose) (compose (g481_part8 S step @compose) (g481_part9 S step @compose))))))))))
end DusartFinitePlain


