-- Prove2me | Definitions.hex_d8.hex_b0.Def_dusart_mesh_upper_group408
-- name    : dusart_mesh_upper_group408
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:43:45.052622+00:00
-- url     : https://prove2.me/theorems/d8b0210d-602f-42c8-8af3-4da2349158f6
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_97.hex_55.Def_dusart_mesh_upper_group408_part00
import Definitions.hex_8a.hex_a6.Def_dusart_mesh_upper_group408_part01
import Definitions.hex_52.hex_93.Def_dusart_mesh_upper_group408_part02
import Definitions.hex_36.hex_bb.Def_dusart_mesh_upper_group408_part03
import Definitions.hex_69.hex_a0.Def_dusart_mesh_upper_group408_part04
import Definitions.hex_72.hex_67.Def_dusart_mesh_upper_group408_part05
import Definitions.hex_e2.hex_e0.Def_dusart_mesh_upper_group408_part06
import Definitions.hex_5a.hex_25.Def_dusart_mesh_upper_group408_part07
import Definitions.hex_a4.hex_e3.Def_dusart_mesh_upper_group408_part08
import Definitions.hex_af.hex_9d.Def_dusart_mesh_upper_group408_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g408 : DusartNumeric.GenericSpec 5233828096 5250605312 5233757602414955 5250535794512304 := by
 intro S step compose
 exact (compose (g408_part0 S step @compose) (compose (g408_part1 S step @compose) (compose (g408_part2 S step @compose) (compose (g408_part3 S step @compose) (compose (g408_part4 S step @compose) (compose (g408_part5 S step @compose) (compose (g408_part6 S step @compose) (compose (g408_part7 S step @compose) (compose (g408_part8 S step @compose) (g408_part9 S step @compose))))))))))
end DusartFinitePlain


