-- Prove2me | Definitions.hex_d6.hex_f9.Def_dusart_mesh_upper_group412
-- name    : dusart_mesh_upper_group412
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:41:53.870978+00:00
-- url     : https://prove2.me/theorems/d6f9ded6-0a3b-4cab-a1e0-728c0599b91a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d8.hex_8e.Def_dusart_mesh_upper_group412_part00
import Definitions.hex_27.hex_b5.Def_dusart_mesh_upper_group412_part01
import Definitions.hex_8c.hex_56.Def_dusart_mesh_upper_group412_part02
import Definitions.hex_7c.hex_44.Def_dusart_mesh_upper_group412_part03
import Definitions.hex_b4.hex_ba.Def_dusart_mesh_upper_group412_part04
import Definitions.hex_47.hex_e6.Def_dusart_mesh_upper_group412_part05
import Definitions.hex_4d.hex_a0.Def_dusart_mesh_upper_group412_part06
import Definitions.hex_a4.hex_77.Def_dusart_mesh_upper_group412_part07
import Definitions.hex_ba.hex_6b.Def_dusart_mesh_upper_group412_part08
import Definitions.hex_70.hex_90.Def_dusart_mesh_upper_group412_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g412 : DusartNumeric.GenericSpec 5300936960 5317714176 5300877885913158 5317647812683125 := by
 intro S step compose
 exact (compose (g412_part0 S step @compose) (compose (g412_part1 S step @compose) (compose (g412_part2 S step @compose) (compose (g412_part3 S step @compose) (compose (g412_part4 S step @compose) (compose (g412_part5 S step @compose) (compose (g412_part6 S step @compose) (compose (g412_part7 S step @compose) (compose (g412_part8 S step @compose) (g412_part9 S step @compose))))))))))
end DusartFinitePlain


