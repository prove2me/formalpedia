-- Prove2me | Definitions.hex_58.hex_61.Def_dusart_mesh_upper_group600
-- name    : dusart_mesh_upper_group600
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:02:49.134987+00:00
-- url     : https://prove2.me/theorems/5861958c-9a4c-4a74-8595-dd3d3060762b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_17.hex_31.Def_dusart_mesh_upper_group600_part00
import Definitions.hex_03.hex_12.Def_dusart_mesh_upper_group600_part01
import Definitions.hex_6d.hex_63.Def_dusart_mesh_upper_group600_part02
import Definitions.hex_4e.hex_19.Def_dusart_mesh_upper_group600_part03
import Definitions.hex_1c.hex_c1.Def_dusart_mesh_upper_group600_part04
import Definitions.hex_70.hex_58.Def_dusart_mesh_upper_group600_part05
import Definitions.hex_65.hex_b6.Def_dusart_mesh_upper_group600_part06
import Definitions.hex_a7.hex_f8.Def_dusart_mesh_upper_group600_part07
import Definitions.hex_ee.hex_1f.Def_dusart_mesh_upper_group600_part08
import Definitions.hex_2d.hex_09.Def_dusart_mesh_upper_group600_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g600 : DusartNumeric.GenericSpec 8455053568 8471830784 8454975843539509 8471751149244558 := by
 intro S step compose
 exact (compose (g600_part0 S step @compose) (compose (g600_part1 S step @compose) (compose (g600_part2 S step @compose) (compose (g600_part3 S step @compose) (compose (g600_part4 S step @compose) (compose (g600_part5 S step @compose) (compose (g600_part6 S step @compose) (compose (g600_part7 S step @compose) (compose (g600_part8 S step @compose) (g600_part9 S step @compose))))))))))
end DusartFinitePlain


