-- Prove2me | Definitions.hex_ce.hex_1c.Def_dusart_mesh_upper_group574
-- name    : dusart_mesh_upper_group574
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:01:50.768988+00:00
-- url     : https://prove2.me/theorems/ce1cae9c-e327-4067-8a14-a6ec8c47725c
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_50.hex_c7.Def_dusart_mesh_upper_group574_part00
import Definitions.hex_b6.hex_c0.Def_dusart_mesh_upper_group574_part01
import Definitions.hex_df.hex_d5.Def_dusart_mesh_upper_group574_part02
import Definitions.hex_cc.hex_a9.Def_dusart_mesh_upper_group574_part03
import Definitions.hex_94.hex_8d.Def_dusart_mesh_upper_group574_part04
import Definitions.hex_b8.hex_e2.Def_dusart_mesh_upper_group574_part05
import Definitions.hex_58.hex_82.Def_dusart_mesh_upper_group574_part06
import Definitions.hex_1d.hex_45.Def_dusart_mesh_upper_group574_part07
import Definitions.hex_8c.hex_eb.Def_dusart_mesh_upper_group574_part08
import Definitions.hex_fa.hex_54.Def_dusart_mesh_upper_group574_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g574 : DusartNumeric.GenericSpec 8018845952 8035623168 8018759507439434 8035530577484113 := by
 intro S step compose
 exact (compose (g574_part0 S step @compose) (compose (g574_part1 S step @compose) (compose (g574_part2 S step @compose) (compose (g574_part3 S step @compose) (compose (g574_part4 S step @compose) (compose (g574_part5 S step @compose) (compose (g574_part6 S step @compose) (compose (g574_part7 S step @compose) (compose (g574_part8 S step @compose) (g574_part9 S step @compose))))))))))
end DusartFinitePlain


