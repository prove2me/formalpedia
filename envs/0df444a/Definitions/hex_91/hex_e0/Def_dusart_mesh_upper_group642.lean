-- Prove2me | Definitions.hex_91.hex_e0.Def_dusart_mesh_upper_group642
-- name    : dusart_mesh_upper_group642
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:04:00.094014+00:00
-- url     : https://prove2.me/theorems/91e065ca-f84a-43f4-ba03-59bd070a1e47
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_37.hex_1b.Def_dusart_mesh_upper_group642_part00
import Definitions.hex_bf.hex_b0.Def_dusart_mesh_upper_group642_part01
import Definitions.hex_e8.hex_d2.Def_dusart_mesh_upper_group642_part02
import Definitions.hex_03.hex_44.Def_dusart_mesh_upper_group642_part03
import Definitions.hex_7a.hex_64.Def_dusart_mesh_upper_group642_part04
import Definitions.hex_25.hex_7b.Def_dusart_mesh_upper_group642_part05
import Definitions.hex_83.hex_a0.Def_dusart_mesh_upper_group642_part06
import Definitions.hex_31.hex_ff.Def_dusart_mesh_upper_group642_part07
import Definitions.hex_c9.hex_81.Def_dusart_mesh_upper_group642_part08
import Definitions.hex_9a.hex_46.Def_dusart_mesh_upper_group642_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g642 : DusartNumeric.GenericSpec 9159696640 9176473856 9159595659876311 9176361435348381 := by
 intro S step compose
 exact (compose (g642_part0 S step @compose) (compose (g642_part1 S step @compose) (compose (g642_part2 S step @compose) (compose (g642_part3 S step @compose) (compose (g642_part4 S step @compose) (compose (g642_part5 S step @compose) (compose (g642_part6 S step @compose) (compose (g642_part7 S step @compose) (compose (g642_part8 S step @compose) (g642_part9 S step @compose))))))))))
end DusartFinitePlain


