-- Prove2me | Definitions.hex_d1.hex_54.Def_dusart_mesh_upper_group483
-- name    : dusart_mesh_upper_group483
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:50:40.10905+00:00
-- url     : https://prove2.me/theorems/d154cb63-7024-4ea5-8229-e5d7c266668f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_14.hex_ed.Def_dusart_mesh_upper_group483_part00
import Definitions.hex_c5.hex_ad.Def_dusart_mesh_upper_group483_part01
import Definitions.hex_7b.hex_5d.Def_dusart_mesh_upper_group483_part02
import Definitions.hex_fd.hex_c0.Def_dusart_mesh_upper_group483_part03
import Definitions.hex_6f.hex_24.Def_dusart_mesh_upper_group483_part04
import Definitions.hex_ec.hex_13.Def_dusart_mesh_upper_group483_part05
import Definitions.hex_67.hex_6f.Def_dusart_mesh_upper_group483_part06
import Definitions.hex_cb.hex_ac.Def_dusart_mesh_upper_group483_part07
import Definitions.hex_6a.hex_9f.Def_dusart_mesh_upper_group483_part08
import Definitions.hex_9b.hex_34.Def_dusart_mesh_upper_group483_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g483 : DusartNumeric.GenericSpec 6492119296 6508896512 6492022894888532 6508809854856894 := by
 intro S step compose
 exact (compose (g483_part0 S step @compose) (compose (g483_part1 S step @compose) (compose (g483_part2 S step @compose) (compose (g483_part3 S step @compose) (compose (g483_part4 S step @compose) (compose (g483_part5 S step @compose) (compose (g483_part6 S step @compose) (compose (g483_part7 S step @compose) (compose (g483_part8 S step @compose) (g483_part9 S step @compose))))))))))
end DusartFinitePlain


