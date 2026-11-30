-- Prove2me | Definitions.hex_2d.hex_9d.Def_dusart_mesh_upper_group488
-- name    : dusart_mesh_upper_group488
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:52:18.571689+00:00
-- url     : https://prove2.me/theorems/2d9ddb15-14eb-4dda-ad6b-cfad0b773a2c
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_cf.hex_2b.Def_dusart_mesh_upper_group488_part00
import Definitions.hex_d9.hex_ec.Def_dusart_mesh_upper_group488_part01
import Definitions.hex_4d.hex_4d.Def_dusart_mesh_upper_group488_part02
import Definitions.hex_e5.hex_7a.Def_dusart_mesh_upper_group488_part03
import Definitions.hex_7d.hex_bf.Def_dusart_mesh_upper_group488_part04
import Definitions.hex_15.hex_9b.Def_dusart_mesh_upper_group488_part05
import Definitions.hex_30.hex_78.Def_dusart_mesh_upper_group488_part06
import Definitions.hex_ac.hex_a2.Def_dusart_mesh_upper_group488_part07
import Definitions.hex_93.hex_12.Def_dusart_mesh_upper_group488_part08
import Definitions.hex_b8.hex_10.Def_dusart_mesh_upper_group488_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g488 : DusartNumeric.GenericSpec 6576005376 6592782592 6575938367990992 6592716179626600 := by
 intro S step compose
 exact (compose (g488_part0 S step @compose) (compose (g488_part1 S step @compose) (compose (g488_part2 S step @compose) (compose (g488_part3 S step @compose) (compose (g488_part4 S step @compose) (compose (g488_part5 S step @compose) (compose (g488_part6 S step @compose) (compose (g488_part7 S step @compose) (compose (g488_part8 S step @compose) (g488_part9 S step @compose))))))))))
end DusartFinitePlain


