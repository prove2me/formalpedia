-- Prove2me | Definitions.hex_ea.hex_23.Def_dusart_mesh_upper_group250
-- name    : dusart_mesh_upper_group250
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:06:07.267924+00:00
-- url     : https://prove2.me/theorems/ea23f17b-b33e-4214-a0c1-f74d2627472f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_03.hex_82.Def_dusart_mesh_upper_group250_part00
import Definitions.hex_e5.hex_3f.Def_dusart_mesh_upper_group250_part01
import Definitions.hex_5d.hex_8d.Def_dusart_mesh_upper_group250_part02
import Definitions.hex_fe.hex_a9.Def_dusart_mesh_upper_group250_part03
import Definitions.hex_28.hex_d2.Def_dusart_mesh_upper_group250_part04
import Definitions.hex_f2.hex_57.Def_dusart_mesh_upper_group250_part05
import Definitions.hex_ba.hex_2a.Def_dusart_mesh_upper_group250_part06
import Definitions.hex_4f.hex_7e.Def_dusart_mesh_upper_group250_part07
import Definitions.hex_db.hex_ab.Def_dusart_mesh_upper_group250_part08
import Definitions.hex_b0.hex_6b.Def_dusart_mesh_upper_group250_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g250 : DusartNumeric.GenericSpec 2583027968 2599805184 2583006060654245 2599787636627402 := by
 intro S step compose
 exact (compose (g250_part0 S step @compose) (compose (g250_part1 S step @compose) (compose (g250_part2 S step @compose) (compose (g250_part3 S step @compose) (compose (g250_part4 S step @compose) (compose (g250_part5 S step @compose) (compose (g250_part6 S step @compose) (compose (g250_part7 S step @compose) (compose (g250_part8 S step @compose) (g250_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g250


