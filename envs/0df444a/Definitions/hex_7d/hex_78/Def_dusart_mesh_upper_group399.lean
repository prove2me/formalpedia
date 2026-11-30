-- Prove2me | Definitions.hex_7d.hex_78.Def_dusart_mesh_upper_group399
-- name    : dusart_mesh_upper_group399
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:39:49.041784+00:00
-- url     : https://prove2.me/theorems/7d78a4b2-cd2d-4552-9374-1f216920a06b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ce.hex_a2.Def_dusart_mesh_upper_group399_part00
import Definitions.hex_9c.hex_a9.Def_dusart_mesh_upper_group399_part01
import Definitions.hex_a3.hex_0c.Def_dusart_mesh_upper_group399_part02
import Definitions.hex_73.hex_41.Def_dusart_mesh_upper_group399_part03
import Definitions.hex_c6.hex_32.Def_dusart_mesh_upper_group399_part04
import Definitions.hex_16.hex_85.Def_dusart_mesh_upper_group399_part05
import Definitions.hex_40.hex_82.Def_dusart_mesh_upper_group399_part06
import Definitions.hex_d3.hex_ff.Def_dusart_mesh_upper_group399_part07
import Definitions.hex_15.hex_44.Def_dusart_mesh_upper_group399_part08
import Definitions.hex_5b.hex_cd.Def_dusart_mesh_upper_group399_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g399 : DusartNumeric.GenericSpec 5082833152 5099610368 5082756276075741 5099525408083713 := by
 intro S step compose
 exact (compose (g399_part0 S step @compose) (compose (g399_part1 S step @compose) (compose (g399_part2 S step @compose) (compose (g399_part3 S step @compose) (compose (g399_part4 S step @compose) (compose (g399_part5 S step @compose) (compose (g399_part6 S step @compose) (compose (g399_part7 S step @compose) (compose (g399_part8 S step @compose) (g399_part9 S step @compose))))))))))
end DusartFinitePlain


