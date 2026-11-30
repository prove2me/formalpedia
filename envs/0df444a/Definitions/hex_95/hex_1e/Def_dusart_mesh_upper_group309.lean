-- Prove2me | Definitions.hex_95.hex_1e.Def_dusart_mesh_upper_group309
-- name    : dusart_mesh_upper_group309
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:21:00.150624+00:00
-- url     : https://prove2.me/theorems/951e333a-1c9d-446b-ad9a-fd41f6953138
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e6.hex_4b.Def_dusart_mesh_upper_group309_part00
import Definitions.hex_08.hex_fc.Def_dusart_mesh_upper_group309_part01
import Definitions.hex_d6.hex_cd.Def_dusart_mesh_upper_group309_part02
import Definitions.hex_9c.hex_e6.Def_dusart_mesh_upper_group309_part03
import Definitions.hex_b7.hex_7a.Def_dusart_mesh_upper_group309_part04
import Definitions.hex_c9.hex_41.Def_dusart_mesh_upper_group309_part05
import Definitions.hex_b2.hex_cc.Def_dusart_mesh_upper_group309_part06
import Definitions.hex_2c.hex_07.Def_dusart_mesh_upper_group309_part07
import Definitions.hex_9b.hex_16.Def_dusart_mesh_upper_group309_part08
import Definitions.hex_a3.hex_1c.Def_dusart_mesh_upper_group309_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g309 : DusartNumeric.GenericSpec 3572883712 3589660928 3572839810092944 3589612528997503 := by
 intro S step compose
 exact (compose (g309_part0 S step @compose) (compose (g309_part1 S step @compose) (compose (g309_part2 S step @compose) (compose (g309_part3 S step @compose) (compose (g309_part4 S step @compose) (compose (g309_part5 S step @compose) (compose (g309_part6 S step @compose) (compose (g309_part7 S step @compose) (compose (g309_part8 S step @compose) (g309_part9 S step @compose))))))))))
end DusartFinitePlain


