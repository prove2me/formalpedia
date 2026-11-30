-- Prove2me | Definitions.hex_1d.hex_22.Def_dusart_mesh_upper_group619
-- name    : dusart_mesh_upper_group619
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:06:12.092993+00:00
-- url     : https://prove2.me/theorems/1d220ed6-dffc-4d2c-b47b-f8533e9ab607
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_80.hex_ef.Def_dusart_mesh_upper_group619_part00
import Definitions.hex_e4.hex_68.Def_dusart_mesh_upper_group619_part01
import Definitions.hex_94.hex_4c.Def_dusart_mesh_upper_group619_part02
import Definitions.hex_66.hex_86.Def_dusart_mesh_upper_group619_part03
import Definitions.hex_2b.hex_c3.Def_dusart_mesh_upper_group619_part04
import Definitions.hex_92.hex_8e.Def_dusart_mesh_upper_group619_part05
import Definitions.hex_05.hex_fd.Def_dusart_mesh_upper_group619_part06
import Definitions.hex_a6.hex_ae.Def_dusart_mesh_upper_group619_part07
import Definitions.hex_8d.hex_ca.Def_dusart_mesh_upper_group619_part08
import Definitions.hex_3d.hex_e5.Def_dusart_mesh_upper_group619_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g619 : DusartNumeric.GenericSpec 8773820672 8790597888 8773726521826864 8790507805655817 := by
 intro S step compose
 exact (compose (g619_part0 S step @compose) (compose (g619_part1 S step @compose) (compose (g619_part2 S step @compose) (compose (g619_part3 S step @compose) (compose (g619_part4 S step @compose) (compose (g619_part5 S step @compose) (compose (g619_part6 S step @compose) (compose (g619_part7 S step @compose) (compose (g619_part8 S step @compose) (g619_part9 S step @compose))))))))))
end DusartFinitePlain


