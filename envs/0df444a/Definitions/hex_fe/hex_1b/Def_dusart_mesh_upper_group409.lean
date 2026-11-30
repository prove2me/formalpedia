-- Prove2me | Definitions.hex_fe.hex_1b.Def_dusart_mesh_upper_group409
-- name    : dusart_mesh_upper_group409
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:42:27.449989+00:00
-- url     : https://prove2.me/theorems/fe1be418-a0b1-44c3-9b38-c0f08f44467c
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_21.hex_2c.Def_dusart_mesh_upper_group409_part00
import Definitions.hex_fd.hex_6f.Def_dusart_mesh_upper_group409_part01
import Definitions.hex_d0.hex_93.Def_dusart_mesh_upper_group409_part02
import Definitions.hex_e2.hex_db.Def_dusart_mesh_upper_group409_part03
import Definitions.hex_f5.hex_bc.Def_dusart_mesh_upper_group409_part04
import Definitions.hex_a7.hex_d0.Def_dusart_mesh_upper_group409_part05
import Definitions.hex_70.hex_ea.Def_dusart_mesh_upper_group409_part06
import Definitions.hex_79.hex_23.Def_dusart_mesh_upper_group409_part07
import Definitions.hex_45.hex_77.Def_dusart_mesh_upper_group409_part08
import Definitions.hex_62.hex_f4.Def_dusart_mesh_upper_group409_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g409 : DusartNumeric.GenericSpec 5250605312 5267382528 5250535794512304 5267313562107754 := by
 intro S step compose
 exact (compose (g409_part0 S step @compose) (compose (g409_part1 S step @compose) (compose (g409_part2 S step @compose) (compose (g409_part3 S step @compose) (compose (g409_part4 S step @compose) (compose (g409_part5 S step @compose) (compose (g409_part6 S step @compose) (compose (g409_part7 S step @compose) (compose (g409_part8 S step @compose) (g409_part9 S step @compose))))))))))
end DusartFinitePlain


