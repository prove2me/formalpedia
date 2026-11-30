-- Prove2me | Definitions.hex_be.hex_f0.Def_dusart_mesh_upper_group317
-- name    : dusart_mesh_upper_group317
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:23:13.646563+00:00
-- url     : https://prove2.me/theorems/bef0e659-9389-4861-af4d-48b38dea0722
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_41.hex_4c.Def_dusart_mesh_upper_group317_part00
import Definitions.hex_d6.hex_bb.Def_dusart_mesh_upper_group317_part01
import Definitions.hex_ac.hex_ab.Def_dusart_mesh_upper_group317_part02
import Definitions.hex_c5.hex_2c.Def_dusart_mesh_upper_group317_part03
import Definitions.hex_1c.hex_f3.Def_dusart_mesh_upper_group317_part04
import Definitions.hex_1e.hex_33.Def_dusart_mesh_upper_group317_part05
import Definitions.hex_94.hex_5b.Def_dusart_mesh_upper_group317_part06
import Definitions.hex_06.hex_23.Def_dusart_mesh_upper_group317_part07
import Definitions.hex_21.hex_ce.Def_dusart_mesh_upper_group317_part08
import Definitions.hex_cd.hex_66.Def_dusart_mesh_upper_group317_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g317 : DusartNumeric.GenericSpec 3707101440 3723878656 3707053860344454 3723847535885833 := by
 intro S step compose
 exact (compose (g317_part0 S step @compose) (compose (g317_part1 S step @compose) (compose (g317_part2 S step @compose) (compose (g317_part3 S step @compose) (compose (g317_part4 S step @compose) (compose (g317_part5 S step @compose) (compose (g317_part6 S step @compose) (compose (g317_part7 S step @compose) (compose (g317_part8 S step @compose) (g317_part9 S step @compose))))))))))
end DusartFinitePlain


