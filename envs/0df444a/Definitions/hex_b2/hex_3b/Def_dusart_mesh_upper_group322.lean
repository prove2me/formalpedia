-- Prove2me | Definitions.hex_b2.hex_3b.Def_dusart_mesh_upper_group322
-- name    : dusart_mesh_upper_group322
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:25:33.751496+00:00
-- url     : https://prove2.me/theorems/b23bf14b-42a2-4a18-bab5-21a0ca527fce
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_4b.hex_95.Def_dusart_mesh_upper_group322_part00
import Definitions.hex_82.hex_75.Def_dusart_mesh_upper_group322_part01
import Definitions.hex_17.hex_c9.Def_dusart_mesh_upper_group322_part02
import Definitions.hex_5b.hex_de.Def_dusart_mesh_upper_group322_part03
import Definitions.hex_2a.hex_48.Def_dusart_mesh_upper_group322_part04
import Definitions.hex_9e.hex_67.Def_dusart_mesh_upper_group322_part05
import Definitions.hex_b5.hex_7c.Def_dusart_mesh_upper_group322_part06
import Definitions.hex_73.hex_88.Def_dusart_mesh_upper_group322_part07
import Definitions.hex_6d.hex_4d.Def_dusart_mesh_upper_group322_part08
import Definitions.hex_a1.hex_ce.Def_dusart_mesh_upper_group322_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g322 : DusartNumeric.GenericSpec 3790987520 3807764736 3790956007525928 3807738705948875 := by
 intro S step compose
 exact (compose (g322_part0 S step @compose) (compose (g322_part1 S step @compose) (compose (g322_part2 S step @compose) (compose (g322_part3 S step @compose) (compose (g322_part4 S step @compose) (compose (g322_part5 S step @compose) (compose (g322_part6 S step @compose) (compose (g322_part7 S step @compose) (compose (g322_part8 S step @compose) (g322_part9 S step @compose))))))))))
end DusartFinitePlain


