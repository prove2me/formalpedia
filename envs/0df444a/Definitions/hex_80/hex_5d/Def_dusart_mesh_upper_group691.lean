-- Prove2me | Definitions.hex_80.hex_5d.Def_dusart_mesh_upper_group691
-- name    : dusart_mesh_upper_group691
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:19:20.168978+00:00
-- url     : https://prove2.me/theorems/805dae53-5318-4856-80db-9f9fbed6b6c7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_33.hex_41.Def_dusart_mesh_upper_group691_part00
import Definitions.hex_1f.hex_c3.Def_dusart_mesh_upper_group691_part01
import Definitions.hex_c4.hex_85.Def_dusart_mesh_upper_group691_part02
import Definitions.hex_d6.hex_1c.Def_dusart_mesh_upper_group691_part03
import Definitions.hex_54.hex_bd.Def_dusart_mesh_upper_group691_part04
import Definitions.hex_44.hex_8b.Def_dusart_mesh_upper_group691_part05
import Definitions.hex_e7.hex_14.Def_dusart_mesh_upper_group691_part06
import Definitions.hex_77.hex_04.Def_dusart_mesh_upper_group691_part07
import Definitions.hex_09.hex_54.Def_dusart_mesh_upper_group691_part08
import Definitions.hex_0d.hex_11.Def_dusart_mesh_upper_group691_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g691 : DusartNumeric.GenericSpec 9981780224 9998557440 9981723314408218 9998509278974729 := by
 intro S step compose
 exact (compose (g691_part0 S step @compose) (compose (g691_part1 S step @compose) (compose (g691_part2 S step @compose) (compose (g691_part3 S step @compose) (compose (g691_part4 S step @compose) (compose (g691_part5 S step @compose) (compose (g691_part6 S step @compose) (compose (g691_part7 S step @compose) (compose (g691_part8 S step @compose) (g691_part9 S step @compose))))))))))
end DusartFinitePlain


